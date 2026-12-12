// rivet: verifies RQ-92-RV32I64NARROW
//! RV32 narrow i64 loads (`i64.load8/16/32_{s,u}`) and stores
//! (`i64.store8/16/32`): kiln against unicorn RV32. Loads compare the whole
//! i64 result (both words, so the derived high word is compared); stores
//! store a value whose high word and upper bytes are non-zero and the
//! harness compares linear memory byte for byte (a store that wrote too many
//! bytes, or the wrong ones, differs). Memarg offsets 0, 2047, 2048 and 4096, at the last
//! in-bounds address and (under `software`) the first out-of-bounds one, in
//! each of `none`, `software` and `mask`.
//!
//! Before the lane every one of these was a loud decline (`unsupported wasm
//! op for RV32 skeleton`), so the presence check in `assert_complete` is the
//! RED half. Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::fmt::Write as _;
use std::path::PathBuf;

use synth_oracle::compare::{EmuOutcome, RefOutcome};
use synth_oracle::emulate::{Cpu, EmuConfig};
use synth_oracle::reference::Imports;
use synth_oracle::synth::{CompileRun, compile};
use synth_oracle::value::WasmValue;
use synth_oracle::{env_for, run_case_env};

const FUEL: u64 = 1_000_000;
const PAGES: u32 = 1;
const MEM: u32 = PAGES * 65536; // a power of two, so `mask` applies

/// (wat op, export tag, access bytes)
const OPS: &[(&str, &str, u32)] = &[
    ("i64.load8_s", "ld8s", 1),
    ("i64.load8_u", "ld8u", 1),
    ("i64.load16_s", "ld16s", 2),
    ("i64.load16_u", "ld16u", 2),
    ("i64.load32_s", "ld32s", 4),
    ("i64.load32_u", "ld32u", 4),
];
/// (wat op, export tag, access bytes)
const STORES: &[(&str, &str, u32)] = &[
    ("i64.store8", "st8", 1),
    ("i64.store16", "st16", 2),
    ("i64.store32", "st32", 4),
];
const OFFSETS: &[u32] = &[0, 2047, 2048, 4096];

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-rv32i64ld-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn compile_rv32(wasm: &[u8], bounds: &str) -> CompileRun {
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, wasm).unwrap();
    let flags = [
        "-b",
        "riscv",
        "--target",
        "esp32c3",
        "--relocatable",
        "--all-exports",
        "--allow-skipped-exports",
        "--safety-bounds",
        bounds,
    ];
    compile(&input, &flags, &dir.join(format!("m-{bounds}.o"))).expect("synth runs")
}

fn fname(tag: &str, off: u32) -> String {
    format!("{tag}_{off:x}")
}

fn module() -> (Vec<u8>, Vec<String>) {
    let mut w = format!("(module (memory {PAGES})\n");
    // Non-zero bytes with the high bit set in places, in every window read.
    for (start, len) in [(0u32, 8192u32), (MEM - 8192, 8192)] {
        let _ = write!(w, "  (data (i32.const {start}) \"");
        for i in start..start + len {
            let b = ((i.wrapping_mul(0x9E37_79B1) >> 13) as u8) ^ (i as u8) | (i as u8 & 0x80);
            let _ = write!(w, "\\{b:02x}");
        }
        w.push_str("\")\n");
    }
    let mut names = Vec::new();
    for (wat, tag, _) in OPS {
        for &off in OFFSETS {
            let name = fname(tag, off);
            let _ = writeln!(
                w,
                "  (func (export \"{name}\") (param i32) (result i64) \
                 local.get 0 {wat} offset={off})"
            );
            names.push(name);
        }
    }
    // The i64 value is built from two i32 halves (hi, lo): a function that
    // READS an i64 parameter is declined on the base.
    for (wat, tag, _) in STORES {
        for &off in OFFSETS {
            let name = fname(tag, off);
            let _ = writeln!(
                w,
                "  (func (export \"{name}\") (param i32 i32 i32) \
                 local.get 0 local.get 1 i64.extend_i32_u i64.const 32 i64.shl \
                 local.get 2 i64.extend_i32_u i64.or {wat} offset={off})"
            );
            names.push(name);
        }
    }
    w.push(')');
    (wat::parse_str(&w).unwrap(), names)
}

/// In-bounds, naturally aligned effective addresses, ending at the last
/// byte of memory.
fn in_bounds(size: u32, off: u32) -> Vec<u32> {
    let a0 = (size - off % size) % size;
    let last = MEM - off - size;
    let mut v = Vec::new();
    for a in [a0, a0 + size, a0 + 64, last] {
        if !v.contains(&a) {
            v.push(a);
        }
    }
    v
}

#[test]
fn rv32_i64_narrow_loads_agree_with_kiln() {
    let cfg = EmuConfig::new(Cpu::Rv32Imac);
    let imports = Imports::new();
    let (wasm, names) = module();
    let env = env_for(&wasm, &imports).unwrap();
    assert_eq!(env.memory.as_ref().map(Vec::len), Some(MEM as usize));
    let mut summary = String::new();
    let mut total = 0usize;
    for bounds in ["none", "software", "mask"] {
        let run = compile_rv32(&wasm, bounds);
        assert!(run.status.success(), "{bounds}: {}", run.stderr);
        let obj = run.object.clone().expect("object");
        let missing: Vec<&String> = names.iter().filter(|e| obj.func(e).is_none()).collect();
        assert!(
            missing.is_empty(),
            "{bounds}: {} of {} functions DECLINED, first {:?}\n{}",
            missing.len(),
            names.len(),
            &missing[..missing.len().min(8)],
            run.stderr
                .lines()
                .filter(|l| l.contains("skipping"))
                .take(4)
                .collect::<Vec<_>>()
                .join("\n")
        );
        let (mut values, mut traps) = (0usize, 0usize);
        for (_, tag, size) in OPS {
            for &off in OFFSETS {
                let f = fname(tag, off);
                let mut cases: Vec<(u32, bool)> = in_bounds(*size, off)
                    .into_iter()
                    .map(|a| (a, false))
                    .collect();
                if bounds == "software" {
                    // First out-of-bounds address, and far out.
                    cases.push((MEM - off - size + 1, true));
                    cases.push((MEM, true));
                    cases.push((0x8000_0000, true));
                }
                for (addr, oob) in cases {
                    let args = vec![WasmValue::I32(addr)];
                    let c = run_case_env(&wasm, &obj, &f, &args, FUEL, &imports, &cfg, &env)
                        .unwrap_or_else(|e| panic!("{bounds}: {f}{args:?}: {e:?}"));
                    assert!(
                        c.verdict.is_agree(),
                        "{bounds}: {f}{args:?}: {:?}\n kiln {:?}\n synth {:?}",
                        c.verdict,
                        c.reference,
                        c.emulator
                    );
                    match (&c.reference, &c.emulator, oob) {
                        (RefOutcome::Values(_), EmuOutcome::Values(_), false) => values += 1,
                        (RefOutcome::Trap { .. }, EmuOutcome::Trap { .. }, true) => traps += 1,
                        other => panic!("{bounds}: {f}{args:?}: unexpected {other:?}"),
                    }
                }
            }
        }
        let _ = writeln!(
            summary,
            "ORACLE rv32-i64-load-narrow {bounds}: {} functions, {values} in-bounds agree, {traps} trap/trap",
            names.len()
        );
        total += values + traps;
    }
    for line in summary.lines() {
        synth_oracle::oracle_line(line);
    }
    synth_oracle::oracle_line(&format!(
        "ORACLE rv32-i64-load-narrow: {total} cases agree across 3 bounds modes"
    ));
    assert!(total > 0);
}

fn store_args(addr: u32, k: u32) -> Vec<WasmValue> {
    let v = 0xA5C3_E187u32.wrapping_mul(k.wrapping_add(1)) ^ addr;
    // High word and every byte of the low word non-zero.
    vec![
        WasmValue::I32(addr),
        WasmValue::I32((v.rotate_left(7) | 0x8100_0001) ^ 0x0F00_0000),
        WasmValue::I32(v | 0x8180_8101),
    ]
}

#[test]
fn rv32_i64_narrow_stores_agree_with_kiln() {
    let cfg = EmuConfig::new(Cpu::Rv32Imac);
    let imports = Imports::new();
    let (wasm, names) = module();
    let env = env_for(&wasm, &imports).unwrap();
    let mut summary = String::new();
    let mut total = 0usize;
    for bounds in ["none", "software", "mask"] {
        let run = compile_rv32(&wasm, bounds);
        assert!(run.status.success(), "{bounds}: {}", run.stderr);
        let obj = run.object.clone().expect("object");
        let missing: Vec<&String> = names.iter().filter(|e| obj.func(e).is_none()).collect();
        assert!(
            missing.is_empty(),
            "{bounds}: {} of {} functions DECLINED, first {:?}",
            missing.len(),
            names.len(),
            &missing[..missing.len().min(8)],
        );
        let (mut values, mut traps) = (0usize, 0usize);
        for (_, tag, size) in STORES {
            for &off in OFFSETS {
                let f = fname(tag, off);
                let mut cases: Vec<(u32, bool)> = in_bounds(*size, off)
                    .into_iter()
                    .map(|a| (a, false))
                    .collect();
                if bounds == "software" {
                    // First out-of-bounds address (memory must stay
                    // unchanged and the access must trap), and far out.
                    cases.push((MEM - off - size + 1, true));
                    cases.push((MEM, true));
                    cases.push((0x8000_0000, true));
                }
                for (k, (addr, oob)) in cases.into_iter().enumerate() {
                    let args = store_args(addr, k as u32);
                    let c = run_case_env(&wasm, &obj, &f, &args, FUEL, &imports, &cfg, &env)
                        .unwrap_or_else(|e| panic!("{bounds}: {f}{args:?}: {e:?}"));
                    assert!(
                        c.verdict.is_agree(),
                        "{bounds}: {f}{args:?}: {:?}\n kiln {:?}\n synth {:?}",
                        c.verdict,
                        c.reference,
                        c.emulator
                    );
                    match (&c.reference, &c.emulator, oob) {
                        (RefOutcome::Values(_), EmuOutcome::Values(_), false) => values += 1,
                        (RefOutcome::Trap { .. }, EmuOutcome::Trap { .. }, true) => traps += 1,
                        other => panic!("{bounds}: {f}{args:?}: unexpected {other:?}"),
                    }
                }
            }
        }
        let _ = writeln!(
            summary,
            "ORACLE rv32-i64-store-narrow {bounds}: {values} in-bounds agree, {traps} trap/trap"
        );
        total += values + traps;
    }
    for line in summary.lines() {
        synth_oracle::oracle_line(line);
    }
    synth_oracle::oracle_line(&format!(
        "ORACLE rv32-i64-store-narrow: {total} cases agree across 3 bounds modes"
    ));
    assert!(total > 0);
}
