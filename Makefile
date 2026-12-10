# Fork maintenance & upstream synchronization targets for tyrchen/anneal
# Keeps `main` and feature branches cleanly synced with `google/anneal`
# without consuming GitHub Actions quota.

UPSTREAM_URL ?= https://github.com/google/anneal.git
UPSTREAM_REMOTE ?= upstream
ORIGIN_REMOTE ?= origin
UPSTREAM_BRANCH ?= main
CARGO_BIN_DIR ?= $(HOME)/.cargo/bin

.PHONY: help ensure-upstream sync-status sync-main sync-branch check-fast install-local release

help:
	@echo "Available targets:"
	@echo "  make sync-status    - Fetch google/anneal and show how far main & current branch are behind"
	@echo "  make sync-main      - Fast-forward local main & origin/main to upstream/main"
	@echo "  make sync-branch    - Run sync-main, merge upstream/main into current branch, and run fast checks"
	@echo "  make check-fast     - Run clippy -D warnings, cargo doc -D warnings, and core scan/prelude tests"
	@echo "  make install-local  - Build release cargo-anneal, atomically install to $(CARGO_BIN_DIR), and refresh skills"
	@echo "  make release VERSION=v0.1.0-scan.X PREV_VERSION=v0.1.0-scan.Y - Tag & publish a new GitHub Release"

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

release:
	@test -n "$(VERSION)" || (echo "error: set VERSION=v0.1.0-scan.X" >&2; exit 1)
	@test -n "$(PREV_VERSION)" || (echo "error: set PREV_VERSION=v0.1.0-scan.Y (for unchanged slim toolchain)" >&2; exit 1)
	@if git rev-parse "$(VERSION)" >/dev/null 2>&1; then \
		echo "error: tag $(VERSION) already exists; never overwrite an existing release" >&2; exit 1; \
	fi
	cargo build --release -p cargo-anneal
	git tag -a "$(VERSION)" -m "Anneal $(VERSION)"
	git push $(ORIGIN_REMOTE) "$(VERSION)"
	@TMP=$$(mktemp -d); \
	trap 'rm -rf "$$TMP"' EXIT; \
	BIN="$$(cargo metadata --no-deps --format-version 1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])')/release/cargo-anneal"; \
	cp "$$BIN" "$$TMP/cargo-anneal"; \
	tar -czf "$$TMP/cargo-anneal-$(VERSION)-aarch64-apple-darwin.tar.gz" -C "$$TMP" cargo-anneal; \
	rm -f "$$TMP/cargo-anneal"; \
	gh release download "$(PREV_VERSION)" --repo tyrchen/anneal -p "anneal-toolchain-$(PREV_VERSION)-aarch64-apple-darwin.tar.zst" -O "$$TMP/anneal-toolchain-$(VERSION)-aarch64-apple-darwin.tar.zst"; \
	(cd "$$TMP" && \
		shasum -a 256 "cargo-anneal-$(VERSION)-aarch64-apple-darwin.tar.gz" > "cargo-anneal-$(VERSION)-aarch64-apple-darwin.tar.gz.sha256" && \
		shasum -a 256 "anneal-toolchain-$(VERSION)-aarch64-apple-darwin.tar.zst" > "anneal-toolchain-$(VERSION)-aarch64-apple-darwin.tar.zst.sha256" && \
		cat "cargo-anneal-$(VERSION)-aarch64-apple-darwin.tar.gz.sha256" "anneal-toolchain-$(VERSION)-aarch64-apple-darwin.tar.zst.sha256" > SHA256SUMS.txt && \
		gh release create "$(VERSION)" --repo tyrchen/anneal --title "Anneal $(VERSION)" --generate-notes \
			"cargo-anneal-$(VERSION)-aarch64-apple-darwin.tar.gz" \
			"cargo-anneal-$(VERSION)-aarch64-apple-darwin.tar.gz.sha256" \
			"anneal-toolchain-$(VERSION)-aarch64-apple-darwin.tar.zst" \
			"anneal-toolchain-$(VERSION)-aarch64-apple-darwin.tar.zst.sha256" \
			SHA256SUMS.txt)

