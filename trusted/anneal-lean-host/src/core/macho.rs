// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure 64-bit little-endian Mach-O (and universal Fat binary) load-command
//! parsing for macOS dynamic-library and `@rpath` auditing.

/// Mach-O 64-bit little-endian magic (`MH_MAGIC_64`).
pub const MH_MAGIC_64: u32 = 0xfeed_facf;

/// Universal (Fat) 32-bit big-endian magic (`FAT_MAGIC`).
pub const FAT_MAGIC: u32 = 0xcafe_babe;

/// Universal (Fat) 32-bit swapped magic (`FAT_CIGAM`).
pub const FAT_CIGAM: u32 = 0xbeba_feca;

/// Mach-O ARM64 CPU type (`CPU_TYPE_ARM64`).
pub const CPU_TYPE_ARM64: u32 = 0x0100_000c;

/// Mach-O x86-64 CPU type (`CPU_TYPE_X86_64`).
pub const CPU_TYPE_X86_64: u32 = 0x0100_0007;

const LC_REQ_DYLD: u32 = 0x8000_0000;
const LC_LOAD_DYLIB: u32 = 0x0c;
const LC_ID_DYLIB: u32 = 0x0d;
const LC_LOAD_WEAK_DYLIB: u32 = 0x18 | LC_REQ_DYLD;
const LC_RPATH: u32 = 0x1c | LC_REQ_DYLD;
const LC_REEXPORT_DYLIB: u32 = 0x1f | LC_REQ_DYLD;

/// Maximum load-command region size accepted by the parser (16 MiB).
const MAX_LOAD_COMMANDS_BYTES: usize = 16 * 1024 * 1024;

/// Maximum number of load commands accepted in one Mach-O slice.
const MAX_LOAD_COMMANDS_COUNT: u32 = 65_536;

/// Extracted dynamic-linker metadata from a 64-bit little-endian Mach-O image.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MachO64Metadata {
    /// Mach-O `cputype` field (for example [`CPU_TYPE_ARM64`]).
    pub cpu_type: u32,
    /// Optional install name from `LC_ID_DYLIB`.
    pub dylib_id: Option<String>,
    /// Dependent libraries from `LC_LOAD_DYLIB`, `LC_LOAD_WEAK_DYLIB`, and
    /// `LC_REEXPORT_DYLIB`.
    pub load_dylibs: Vec<String>,
    /// Search paths declared via `LC_RPATH`.
    pub rpaths: Vec<String>,
}

fn read_u32_le(bytes: &[u8], offset: usize) -> Option<u32> {
    let slice = bytes.get(offset..offset.checked_add(4)?)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u32_be(bytes: &[u8], offset: usize) -> Option<u32> {
    let slice = bytes.get(offset..offset.checked_add(4)?)?;
    Some(u32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn decode_lc_str(cmd_bytes: &[u8], str_offset: usize, label: &str) -> Result<String, String> {
    if str_offset >= cmd_bytes.len() {
        return Err(format!(
            "Mach-O load command string offset {str_offset} out of bounds in {label}"
        ));
    }
    let tail = &cmd_bytes[str_offset..];
    let nul = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
    if nul == 0 {
        return Err(format!("empty Mach-O load command string in {label}"));
    }
    let raw = &tail[..nul];
    let text = std::str::from_utf8(raw)
        .map_err(|_| format!("non-UTF-8 Mach-O load command string in {label}"))?;
    if text.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(format!("control character in Mach-O load command string in {label}"));
    }
    Ok(text.to_owned())
}

/// Locate a single-architecture Mach-O slice inside `bytes` for `preferred_cpu`
/// (supporting both thin 64-bit Mach-O files and 32-bit universal Fat
/// containers).
pub fn select_macho64_slice<'a>(
    bytes: &'a [u8],
    preferred_cpu: u32,
    label: &str,
) -> Result<&'a [u8], String> {
    let magic_le = read_u32_le(bytes, 0)
        .ok_or_else(|| format!("{label} is too short to contain a Mach-O header"))?;
    if magic_le == MH_MAGIC_64 {
        return Ok(bytes);
    }
    let magic_be = read_u32_be(bytes, 0)
        .ok_or_else(|| format!("{label} is too short to contain a Fat Mach-O header"))?;
    if magic_be != FAT_MAGIC && magic_le != FAT_CIGAM {
        return Err(format!(
            "{label} is not a 64-bit little-endian Mach-O or Fat binary (magic=0x{magic_le:08x})"
        ));
    }
    let nfat_arch =
        read_u32_be(bytes, 4).ok_or_else(|| format!("{label} truncated Fat Mach-O nfat_arch"))?;
    if nfat_arch == 0 || nfat_arch > 32 {
        return Err(format!("invalid Fat Mach-O slice count {nfat_arch} in {label}"));
    }
    let table_end = 8usize
        .checked_add(
            (nfat_arch as usize)
                .checked_mul(20)
                .ok_or_else(|| format!("Fat Mach-O table size overflow in {label}"))?,
        )
        .ok_or_else(|| format!("Fat Mach-O header overflow in {label}"))?;
    if table_end > bytes.len() {
        return Err(format!("truncated Fat Mach-O arch table in {label}"));
    }
    for idx in 0..(nfat_arch as usize) {
        let base = 8 + idx * 20;
        let cpu =
            read_u32_be(bytes, base).ok_or_else(|| format!("truncated Fat entry in {label}"))?;
        let offset = read_u32_be(bytes, base + 8)
            .ok_or_else(|| format!("truncated Fat offset in {label}"))?
            as usize;
        let size = read_u32_be(bytes, base + 12)
            .ok_or_else(|| format!("truncated Fat size in {label}"))? as usize;
        if cpu == preferred_cpu {
            let end = offset
                .checked_add(size)
                .ok_or_else(|| format!("Fat Mach-O slice overflow in {label}"))?;
            if end > bytes.len() {
                return Err(format!("Fat Mach-O slice out of bounds in {label}"));
            }
            return Ok(&bytes[offset..end]);
        }
    }
    Err(format!("Fat Mach-O {label} contains no slice for cpu_type 0x{preferred_cpu:08x}"))
}

/// Parse 64-bit little-endian Mach-O dynamic-linker load commands from `bytes`.
pub fn parse_macho64_metadata(
    bytes: &[u8],
    preferred_cpu: u32,
    label: &str,
) -> Result<MachO64Metadata, String> {
    let slice = select_macho64_slice(bytes, preferred_cpu, label)?;
    if slice.len() < 32 {
        return Err(format!("truncated 64-bit Mach-O header in {label}"));
    }
    let magic =
        read_u32_le(slice, 0).ok_or_else(|| format!("truncated Mach-O magic in {label}"))?;
    if magic != MH_MAGIC_64 {
        return Err(format!(
            "selected slice in {label} is not 64-bit little-endian Mach-O (magic=0x{magic:08x})"
        ));
    }
    let cpu_type =
        read_u32_le(slice, 4).ok_or_else(|| format!("truncated Mach-O cputype in {label}"))?;
    let ncmds =
        read_u32_le(slice, 16).ok_or_else(|| format!("truncated Mach-O ncmds in {label}"))?;
    let sizeofcmds = read_u32_le(slice, 20)
        .ok_or_else(|| format!("truncated Mach-O sizeofcmds in {label}"))?
        as usize;
    if ncmds > MAX_LOAD_COMMANDS_COUNT || sizeofcmds > MAX_LOAD_COMMANDS_BYTES {
        return Err(format!(
            "Mach-O load-command region exceeds bounds (ncmds={ncmds}, sizeofcmds={sizeofcmds}) in {label}"
        ));
    }
    let cmds_end = 32usize
        .checked_add(sizeofcmds)
        .ok_or_else(|| format!("Mach-O load-command end overflow in {label}"))?;
    if cmds_end > slice.len() {
        return Err(format!("Mach-O load-command table out of bounds in {label}"));
    }

    let mut meta = MachO64Metadata { cpu_type, ..MachO64Metadata::default() };
    let mut cursor = 32usize;
    for _ in 0..ncmds {
        let cmd = read_u32_le(slice, cursor)
            .ok_or_else(|| format!("truncated Mach-O load command header in {label}"))?;
        let cmdsize = read_u32_le(slice, cursor + 4)
            .ok_or_else(|| format!("truncated Mach-O cmdsize in {label}"))?
            as usize;
        if cmdsize < 8 || !cmdsize.is_multiple_of(8) {
            return Err(format!("invalid Mach-O cmdsize {cmdsize} in {label}"));
        }
        let next = cursor
            .checked_add(cmdsize)
            .ok_or_else(|| format!("Mach-O load command offset overflow in {label}"))?;
        if next > cmds_end {
            return Err(format!("Mach-O load command extends past sizeofcmds in {label}"));
        }
        let cmd_bytes = &slice[cursor..next];
        match cmd {
            LC_LOAD_DYLIB | LC_LOAD_WEAK_DYLIB | LC_REEXPORT_DYLIB => {
                if cmdsize < 24 {
                    return Err(format!("truncated dylib_command in {label}"));
                }
                let name_off = read_u32_le(cmd_bytes, 8).unwrap_or(0) as usize;
                meta.load_dylibs.push(decode_lc_str(cmd_bytes, name_off, label)?);
            }
            LC_ID_DYLIB => {
                if cmdsize < 24 {
                    return Err(format!("truncated LC_ID_DYLIB in {label}"));
                }
                let name_off = read_u32_le(cmd_bytes, 8).unwrap_or(0) as usize;
                meta.dylib_id = Some(decode_lc_str(cmd_bytes, name_off, label)?);
            }
            LC_RPATH => {
                if cmdsize < 12 {
                    return Err(format!("truncated LC_RPATH in {label}"));
                }
                let path_off = read_u32_le(cmd_bytes, 8).unwrap_or(0) as usize;
                meta.rpaths.push(decode_lc_str(cmd_bytes, path_off, label)?);
            }
            _ => {}
        }
        cursor = next;
    }
    Ok(meta)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_dylib_cmd(cmd: u32, path: &str) -> Vec<u8> {
        let mut raw = Vec::new();
        let name_off: u32 = 24;
        let mut str_bytes = path.as_bytes().to_vec();
        str_bytes.push(0);
        let unaligned = (name_off as usize) + str_bytes.len();
        let cmdsize = (unaligned + 7) & !7;
        raw.extend_from_slice(&cmd.to_le_bytes());
        raw.extend_from_slice(&(cmdsize as u32).to_le_bytes());
        raw.extend_from_slice(&name_off.to_le_bytes());
        raw.extend_from_slice(&0u32.to_le_bytes()); // timestamp
        raw.extend_from_slice(&0u32.to_le_bytes()); // current_version
        raw.extend_from_slice(&0u32.to_le_bytes()); // compat_version
        raw.extend_from_slice(&str_bytes);
        raw.resize(cmdsize, 0);
        raw
    }

    fn build_rpath_cmd(path: &str) -> Vec<u8> {
        let mut raw = Vec::new();
        let path_off: u32 = 12;
        let mut str_bytes = path.as_bytes().to_vec();
        str_bytes.push(0);
        let unaligned = (path_off as usize) + str_bytes.len();
        let cmdsize = (unaligned + 7) & !7;
        raw.extend_from_slice(&LC_RPATH.to_le_bytes());
        raw.extend_from_slice(&(cmdsize as u32).to_le_bytes());
        raw.extend_from_slice(&path_off.to_le_bytes());
        raw.extend_from_slice(&str_bytes);
        raw.resize(cmdsize, 0);
        raw
    }

    fn build_thin_macho64(cpu: u32, cmds: &[Vec<u8>]) -> Vec<u8> {
        let sizeofcmds: usize = cmds.iter().map(Vec::len).sum();
        let mut out = Vec::with_capacity(32 + sizeofcmds);
        out.extend_from_slice(&MH_MAGIC_64.to_le_bytes());
        out.extend_from_slice(&cpu.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes()); // cpusubtype
        out.extend_from_slice(&2u32.to_le_bytes()); // MH_EXECUTE
        out.extend_from_slice(&(cmds.len() as u32).to_le_bytes());
        out.extend_from_slice(&(sizeofcmds as u32).to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes()); // flags
        out.extend_from_slice(&0u32.to_le_bytes()); // reserved
        for c in cmds {
            out.extend_from_slice(c);
        }
        out
    }

    #[test]
    fn parses_thin_arm64_macho64_dylibs_and_rpaths() {
        let cmds = vec![
            build_dylib_cmd(LC_ID_DYLIB, "@rpath/librustc_driver-abc.dylib"),
            build_dylib_cmd(LC_LOAD_DYLIB, "/usr/lib/libSystem.B.dylib"),
            build_dylib_cmd(LC_LOAD_WEAK_DYLIB, "@rpath/libLLVM.dylib"),
            build_rpath_cmd("@executable_path/../lib"),
        ];
        let image = build_thin_macho64(CPU_TYPE_ARM64, &cmds);
        let meta = parse_macho64_metadata(&image, CPU_TYPE_ARM64, "test.dylib").unwrap();
        assert_eq!(meta.cpu_type, CPU_TYPE_ARM64);
        assert_eq!(meta.dylib_id.as_deref(), Some("@rpath/librustc_driver-abc.dylib"));
        assert_eq!(meta.load_dylibs, vec!["/usr/lib/libSystem.B.dylib", "@rpath/libLLVM.dylib"]);
        assert_eq!(meta.rpaths, vec!["@executable_path/../lib"]);
    }

    #[test]
    fn parses_universal_fat_binary_selecting_arm64_slice() {
        let arm_slice = build_thin_macho64(
            CPU_TYPE_ARM64,
            &[build_dylib_cmd(LC_LOAD_DYLIB, "/usr/lib/libSystem.B.dylib")],
        );
        let mut fat = Vec::new();
        fat.extend_from_slice(&FAT_MAGIC.to_be_bytes());
        fat.extend_from_slice(&1u32.to_be_bytes());
        let slice_off = 64u32;
        fat.extend_from_slice(&CPU_TYPE_ARM64.to_be_bytes());
        fat.extend_from_slice(&0u32.to_be_bytes());
        fat.extend_from_slice(&slice_off.to_be_bytes());
        fat.extend_from_slice(&(arm_slice.len() as u32).to_be_bytes());
        fat.extend_from_slice(&0u32.to_be_bytes());
        fat.resize(slice_off as usize, 0);
        fat.extend_from_slice(&arm_slice);

        let meta = parse_macho64_metadata(&fat, CPU_TYPE_ARM64, "fat.bin").unwrap();
        assert_eq!(meta.cpu_type, CPU_TYPE_ARM64);
        assert_eq!(meta.load_dylibs, vec!["/usr/lib/libSystem.B.dylib"]);
    }

    #[test]
    fn rejects_non_macho_and_truncated_commands() {
        assert!(parse_macho64_metadata(b"\x7fELF00000000", CPU_TYPE_ARM64, "elf").is_err());
        let mut bad = build_thin_macho64(CPU_TYPE_ARM64, &[build_rpath_cmd("/usr/lib")]);
        bad.truncate(bad.len() - 4);
        assert!(parse_macho64_metadata(&bad, CPU_TYPE_ARM64, "trunc").is_err());
    }
}
