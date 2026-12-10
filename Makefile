# Fork maintenance & upstream synchronization targets for tyrchen/anneal
# Keeps `main` and feature branches cleanly synced with `google/anneal`
# without consuming GitHub Actions quota.

UPSTREAM_URL ?= https://github.com/google/anneal.git
UPSTREAM_REMOTE ?= upstream
ORIGIN_REMOTE ?= origin
UPSTREAM_BRANCH ?= main
CARGO_BIN_DIR ?= $(HOME)/.cargo/bin

.PHONY: help ensure-upstream sync-status sync-main sync-branch check-fast install-local

help:
	@echo "Available targets:"
	@echo "  make sync-status    - Fetch google/anneal and show how far main & current branch are behind"
	@echo "  make sync-main      - Fast-forward local main & origin/main to upstream/main"
	@echo "  make sync-branch    - Run sync-main, merge upstream/main into current branch, and run fast checks"
	@echo "  make check-fast     - Run clippy -D warnings, cargo doc -D warnings, and core scan/prelude tests"
	@echo "  make install-local  - Build release cargo-anneal, atomically install to $(CARGO_BIN_DIR), and refresh skills"

ensure-upstream:
	@if ! git remote get-url $(UPSTREAM_REMOTE) >/dev/null 2>&1; then \
		echo "Adding remote $(UPSTREAM_REMOTE) -> $(UPSTREAM_URL)"; \
		git remote add $(UPSTREAM_REMOTE) $(UPSTREAM_URL); \
	fi
	@git fetch $(UPSTREAM_REMOTE) $(UPSTREAM_BRANCH)

sync-status: ensure-upstream
	@CUR=$$(git rev-parse --abbrev-ref HEAD); \
	MAIN_BEHIND=$$(git rev-list --count $(ORIGIN_REMOTE)/$(UPSTREAM_BRANCH)..$(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH)); \
	CUR_BEHIND=$$(git rev-list --count HEAD..$(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH)); \
	echo "Upstream HEAD : $$(git log -1 --oneline $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH))"; \
	echo "origin/main   : $$MAIN_BEHIND commit(s) behind $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH)"; \
	echo "$$CUR : $$CUR_BEHIND commit(s) behind $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH)"; \
	if [ "$$CUR_BEHIND" -gt 0 ]; then \
		echo ""; \
		echo "New upstream commits:"; \
		git log --oneline -n 20 HEAD..$(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH); \
	fi

sync-main: ensure-upstream
	@CUR=$$(git rev-parse --abbrev-ref HEAD); \
	if [ "$$CUR" = "$(UPSTREAM_BRANCH)" ]; then \
		git merge --ff-only $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH); \
	else \
		git branch -f $(UPSTREAM_BRANCH) $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH); \
	fi
	@git push $(ORIGIN_REMOTE) $(UPSTREAM_BRANCH)
	@echo "Synced local $(UPSTREAM_BRANCH) and $(ORIGIN_REMOTE)/$(UPSTREAM_BRANCH) to $$(git rev-parse --short $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH))"

sync-branch: sync-main
	@CUR=$$(git rev-parse --abbrev-ref HEAD); \
	if [ "$$CUR" = "$(UPSTREAM_BRANCH)" ]; then \
		echo "Already on $(UPSTREAM_BRANCH); nothing else to merge."; \
	else \
		echo "Merging $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH) into $$CUR ..."; \
		git merge $(UPSTREAM_REMOTE)/$(UPSTREAM_BRANCH); \
		$(MAKE) check-fast; \
	fi

check-fast:
	cargo clippy -p cargo-anneal --lib -- -D warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --no-deps -p cargo-anneal
	./ci/check_non_stable_version.sh
	TMPDIR=/private/tmp cargo test -p cargo-anneal --lib -- prelude_lib:: cli:: macho macos_seatbelt v12_ v13_ v14_

install-local:
	cargo build --release -p cargo-anneal
	@BIN="$$(cargo metadata --no-deps --format-version 1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])')/release/cargo-anneal"; \
	mkdir -p "$(CARGO_BIN_DIR)"; \
	cp "$$BIN" "$(CARGO_BIN_DIR)/cargo-anneal.tmp"; \
	mv -f "$(CARGO_BIN_DIR)/cargo-anneal.tmp" "$(CARGO_BIN_DIR)/cargo-anneal"; \
	echo "Atomically installed $(CARGO_BIN_DIR)/cargo-anneal"
	cargo anneal skill --install
	cargo anneal prelude verify
