//! Safety manifest — sidecar JSON describing the runtime safety checks
//! baked into a compiled ELF. Phase 1 of `docs/binary-safety-design.md` §2.
//!
//! The manifest is intentionally small in Phase 1 (memory bounds + div traps).
//! Later phases extend it with stack-overflow, CFI, prologue, poison, and
//! component-model knobs. The schema is forward-compatible: consumers should
//! treat unknown keys as informational and unknown values as opaque strings.
//!
//! Path convention: when the compiler emits `foo.elf`, it writes
//! `foo.safety-manifest.json` next to it.

use crate::backend::SafetyBounds;
use std::path::{Path, PathBuf};

/// Compile-time safety profile that ends up in the manifest sidecar.
///
/// Each field maps to one row of §3 in the binary-safety design doc; in
/// Phase 1 only `safety_bounds`, `safety_div_zero`, and
/// `safety_div_overflow` carry meaningful values. Other knobs are stubbed
/// as `false`/`"none"` so consumers see the schema shape and can detect
/// when a future synth release turns them on.
#[derive(Debug, Clone)]
pub struct SafetyManifest {
    /// `CARGO_PKG_VERSION` of the synth release that produced the ELF.
    pub synth_version: String,
    /// LLVM-style target triple (e.g. `thumbv7em-none-eabi`,
    /// `riscv32imac-unknown-none-elf`).
    pub target_triple: String,
    /// Memory-bounds enforcement strategy.
    pub safety_bounds: SafetyBounds,
    /// WASM-required divide-by-zero trap is emitted at every i*.div_* /
    /// i*.rem_* site. Phase 1: always `true` on both backends.
    pub safety_div_zero: bool,
    /// WASM-required signed-division overflow (INT_MIN / -1) trap. Phase 1:
    /// `true` on ARM (already shipped) and `true` on RV32 (added this phase).
    pub safety_div_overflow: bool,
    /// Linear-memory size in bytes that the bounds/mask check was sized for.
    /// Recorded so an auditor can spot a manifest/ELF mismatch.
    ///
    /// #1826: a u64 so an AArch64 object for a 65536-page memory can record
    /// the 4294967296 bytes its code is sized for. Every value a u32 could
    /// hold prints the same digits, so every other manifest is unchanged.
    pub linear_memory_bytes: u64,
    /// RQ-68-MPUHONEST (#1284, #1145): WHO programs the MPU when
    /// `safety_bounds` is `mpu`. synth emits no MPU programming on any path,
    /// so the only accepted value is `"embedder"` — the caller acknowledged
    /// the obligation with `--embedder-mpu` on an ARM `--relocatable` object.
    /// `None` omits the key, so every manifest that is not an
    /// embedder-programmed `mpu` object is byte-identical to before.
    pub mpu_programming: Option<String>,
    /// RQ-92-EMBEDPROT (#1811): `--embedder-protects` was accepted — the
    /// EMBEDDER protects linear memory with host page protection and synth
    /// emitted no per-access bounds check. The value is the size, in bytes, of
    /// the address window above the linear-memory base that an emitted access
    /// can touch (the backend's `EMBEDDER_WINDOW_BYTES`), which the embedder
    /// must reserve. When set, `safety_bounds` serialises as
    /// `"embedder-protects"` — never `"none"`, which would read as
    /// unprotected — and the manifest gains `"memory_protection":
    /// "embedder-page-protection"` and `"embedder_window_bytes"`. `None` omits
    /// all of it, so every other manifest is byte-identical to before.
    pub embedder_window_bytes: Option<u64>,
    /// The embedder obligation an ARM `--relocatable --safety-bounds software`
    /// object was compiled under: R10 (memory 0's size in bytes) is AT LEAST
    /// this many bytes — memory 0's declared initial size
    /// (`CompileConfig::arm_memory0_size_floor`). The bounds guard of an
    /// access no larger than this omits its "memory smaller than the access"
    /// arm, so an R10 below it turns out-of-bounds accesses into silent
    /// reads/writes instead of traps. `synth verify-embedder
    /// --safety-manifest` checks a boot shim against it. `None` (no such
    /// assumption was compiled in) omits the key, so every other manifest is
    /// byte-identical to before.
    pub embedder_r10_min_bytes: Option<u32>,
}

/// RQ-92-EMBEDPROT (#1811): the `safety_bounds` value a manifest records for
/// an `--embedder-protects` object.
pub const EMBEDDER_PROTECTS_BOUNDS: &str = "embedder-protects";

impl SafetyManifest {
    /// Serialise to pretty-printed JSON. Deliberately handwritten to avoid
    /// pulling `serde_derive` into `synth-core` (which is upstream of every
    /// backend and the proof-extraction toolchain).
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        out.push_str(&format!(
            "  \"synth_version\": {},\n",
            json_string(&self.synth_version)
        ));
        out.push_str(&format!(
            "  \"target_triple\": {},\n",
            json_string(&self.target_triple)
        ));
        // RQ-92-EMBEDPROT (#1811): an embedder-protected object carries no
        // inline guard, but it is not `none`: the obligation moved.
        let bounds = if self.embedder_window_bytes.is_some() {
            EMBEDDER_PROTECTS_BOUNDS
        } else {
            self.safety_bounds.as_str()
        };
        out.push_str(&format!("  \"safety_bounds\": {},\n", json_string(bounds)));
        out.push_str(&format!(
            "  \"safety_div_zero\": {},\n",
            self.safety_div_zero
        ));
        out.push_str(&format!(
            "  \"safety_div_overflow\": {},\n",
            self.safety_div_overflow
        ));
        out.push_str(&format!(
            "  \"linear_memory_bytes\": {}",
            self.linear_memory_bytes
        ));
        if let Some(who) = &self.mpu_programming {
            out.push_str(&format!(",\n  \"mpu_programming\": {}", json_string(who)));
        }
        if let Some(window) = self.embedder_window_bytes {
            out.push_str(",\n  \"memory_protection\": \"embedder-page-protection\"");
            out.push_str(&format!(",\n  \"embedder_window_bytes\": {window}"));
        }
        if let Some(floor) = self.embedder_r10_min_bytes {
            out.push_str(&format!(",\n  \"embedder_r10_min_bytes\": {floor}"));
        }
        out.push_str("\n}\n");
        out
    }

    /// Compute the manifest path next to an output ELF: replaces the file
    /// extension with `.safety-manifest.json` (or appends it if no extension).
    /// Examples:
    /// - `foo.elf` → `foo.safety-manifest.json`
    /// - `out` → `out.safety-manifest.json`
    pub fn sidecar_path(elf_path: &Path) -> PathBuf {
        let mut p = elf_path.to_path_buf();
        // `set_extension` clobbers the dot before the extension, so emit
        // a compound suffix explicitly.
        let stem = elf_path
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_else(|| "out".to_string());
        p.set_file_name(format!("{}.safety-manifest.json", stem));
        p
    }
}

/// Minimal JSON-string escaper sufficient for our short, ASCII-only fields.
fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn sample() -> SafetyManifest {
        SafetyManifest {
            synth_version: "0.3.1".to_string(),
            target_triple: "thumbv7em-none-eabi".to_string(),
            safety_bounds: SafetyBounds::Mpu,
            safety_div_zero: true,
            safety_div_overflow: true,
            linear_memory_bytes: 65536,
            mpu_programming: Some("embedder".to_string()),
            embedder_window_bytes: None,
            embedder_r10_min_bytes: None,
        }
    }

    /// The R10 floor is recorded exactly when one was compiled in, and its
    /// absence leaves the manifest's bytes alone.
    #[test]
    fn json_records_the_r10_floor_only_when_assumed() {
        let base = SafetyManifest {
            safety_bounds: SafetyBounds::Software,
            mpu_programming: None,
            ..sample()
        };
        assert!(!base.to_json().contains("embedder_r10_min_bytes"));
        let floored = SafetyManifest {
            embedder_r10_min_bytes: Some(65536),
            ..base.clone()
        };
        let json = floored.to_json();
        assert!(json.ends_with(
            "\"linear_memory_bytes\": 65536,\n  \"embedder_r10_min_bytes\": 65536\n}\n"
        ));
        assert_eq!(
            json.replace(",\n  \"embedder_r10_min_bytes\": 65536", ""),
            base.to_json()
        );
    }

    #[test]
    fn sidecar_path_strips_elf_extension() {
        let p = SafetyManifest::sidecar_path(&PathBuf::from("/tmp/foo.elf"));
        assert_eq!(p, PathBuf::from("/tmp/foo.safety-manifest.json"));
    }

    #[test]
    fn sidecar_path_handles_missing_extension() {
        let p = SafetyManifest::sidecar_path(&PathBuf::from("out"));
        assert_eq!(p, PathBuf::from("out.safety-manifest.json"));
    }

    #[test]
    fn json_round_trip_shape() {
        let json = sample().to_json();
        assert!(json.contains("\"synth_version\": \"0.3.1\""));
        assert!(json.contains("\"target_triple\": \"thumbv7em-none-eabi\""));
        assert!(json.contains("\"safety_bounds\": \"mpu\""));
        assert!(json.contains("\"safety_div_zero\": true"));
        assert!(json.contains("\"safety_div_overflow\": true"));
        assert!(json.contains("\"linear_memory_bytes\": 65536"));
        assert!(json.contains("\"mpu_programming\": \"embedder\""));
    }

    #[test]
    fn json_omits_mpu_programming_when_absent_1284() {
        // Every manifest that is not an embedder-programmed `mpu` object keeps
        // its pre-v0.68 shape byte-for-byte.
        let m = SafetyManifest {
            safety_bounds: SafetyBounds::Software,
            mpu_programming: None,
            ..sample()
        };
        let json = m.to_json();
        assert!(!json.contains("mpu_programming"));
        assert!(json.ends_with("\"linear_memory_bytes\": 65536\n}\n"));
    }

    #[test]
    fn json_escapes_quotes_in_triple() {
        let m = SafetyManifest {
            target_triple: "weird-\"quoted\"-triple".to_string(),
            ..sample()
        };
        let json = m.to_json();
        assert!(json.contains("weird-\\\"quoted\\\"-triple"));
    }

    #[test]
    fn json_embedder_protects_never_reads_none_1811() {
        // The object's codegen mode is `None` (no inline guard), but the
        // manifest must record the moved obligation, not "unprotected".
        let m = SafetyManifest {
            target_triple: "aarch64-unknown-none".to_string(),
            safety_bounds: SafetyBounds::None,
            mpu_programming: None,
            embedder_window_bytes: Some(8_589_934_598),
            ..sample()
        };
        let json = m.to_json();
        assert!(json.contains("\"safety_bounds\": \"embedder-protects\""));
        assert!(!json.contains("\"none\""));
        assert!(json.contains("\"memory_protection\": \"embedder-page-protection\""));
        assert!(json.ends_with("\"embedder_window_bytes\": 8589934598\n}\n"));
    }

    #[test]
    fn json_none_bounds_serialises() {
        let m = SafetyManifest {
            safety_bounds: SafetyBounds::None,
            ..sample()
        };
        assert!(m.to_json().contains("\"safety_bounds\": \"none\""));
    }
}
