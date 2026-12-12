//! #1826: a 65536-page (4 GiB) memory 0 on `-b aarch64`, executed on unicorn
//! AArch64 (cortex-a53).
//!
//! synth carried memory 0's size as a u32, which saturates 65536 x 65536 to
//! 4294967295: `memory.size` answered 65535 and every access whose LAST byte
//! is byte 0xFFFFFFFF trapped. Each test below compiles a probe module and
//! runs it with x28 at a sparse map of the memory: its first page, and its
//! LAST 64 KiB, and nothing at or above `x28 + 2^32`. So an access the
//! bounds check wrongly admits past the end faults on unmapped memory
//! instead of passing silently, and an access it wrongly refuses traps at
//! `brk` where wasm returns a value.
//!
//! EXPECTED VALUES ARE SPEC-DERIVED, NOT KILN'S. kiln (rev fa16dc8) can
//! instantiate a 65536-page memory, but materializes all of it: its
//! `Memory::new` copies a zeroed `vec![0u8; initial_bytes]` into the
//! provider, and this crate's `reference::execute_seq` copies the whole of
//! memory 0 back after every call. That is two 4 GiB buffers resident per
//! call, which is not a cost to put on a shared CI runner, so no kiln run is
//! made here. The wanted outcomes are the spec's: `memory.size` is the page
//! count; an access traps iff any byte of it lies past the memory's last
//! byte; loads are little-endian over the bytes
//! mapped; `memory.grow(n > 0)` may fail with -1 (synth's memory is a fixed
//! buffer, and at 65536 pages every engine must fail it); `memory.fill` and
//! `memory.copy` trap before writing anything iff a range ends past the
//! memory. The same cases were run locally against wasmtime 41.0.0 and on
//! this backend's output executed natively (arm64 macOS); that table is in
//! the PR, not in CI.
//!
//! Legs: the CLI module path under the default `--safety-bounds software`;
//! the published `AArch64Backend::compile_module` with a caller config that
//! sets `linear_memory_bytes` from `initial_bytes()` (the shape the library
//! tests use); `--embedder-protects` (which refused this memory before
//! #1826); a data segment in a 4 GiB memory, through `__synth_init_memory`,
//! and the named refusal of one that reaches byte 0xFFFFFFFF (see
//! `data_init::plan`); the single-function path (`--func-name`); and a
//! 65535-page control, whose behaviour must not move.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_backend_aarch64::AArch64Backend;
use synth_core::backend::{Backend, CompileConfig, SafetyBounds};
use synth_core::wasm_decoder::decode_wasm_module;
use synth_oracle::compare::EmuOutcome;
use synth_oracle::emulate::{self, Cpu, EmuConfig, MEM_BASE};
use synth_oracle::synth::{CompiledObject, Machine, compile};
use synth_oracle::value::{Signature, ValType, WasmValue, export_signature};

/// The memory's first page and its last 64 KiB are mapped.
const LOW: usize = 0x1000;
const HIGH: usize = 0x1_0000;

fn wat(pages: u32) -> String {
    format!(
        r#"(module
  (memory {pages})
  (func (export "sz") (result i32) memory.size)
  (func (export "grow") (param i32) (result i32) (memory.grow (local.get 0)))
  (func (export "ld8") (param i32) (result i32) (i32.load8_u (local.get 0)))
  (func (export "ld8o1") (param i32) (result i32) (i32.load8_u offset=1 (local.get 0)))
  (func (export "ld16") (param i32) (result i32) (i32.load16_u (local.get 0)))
  (func (export "ld32") (param i32) (result i32) (i32.load (local.get 0)))
  (func (export "ld32o4") (param i32) (result i32) (i32.load offset=4 (local.get 0)))
  (func (export "ld64") (param i32) (result i64) (i64.load (local.get 0)))
  (func (export "st8") (param i32 i32) (i32.store8 (local.get 0) (local.get 1)))
  (func (export "st16") (param i32 i32) (i32.store16 (local.get 0) (local.get 1)))
  (func (export "st32") (param i32 i32) (i32.store (local.get 0) (local.get 1)))
  (func (export "st64") (param i32 i64) (i64.store (local.get 0) (local.get 1)))
  (func (export "st64o8") (param i32 i64) (i64.store offset=8 (local.get 0) (local.get 1)))
  (func (export "fill") (param i32 i32 i32) (memory.fill (local.get 0) (local.get 1) (local.get 2)))
  (func (export "copy") (param i32 i32 i32) (memory.copy (local.get 0) (local.get 1) (local.get 2)))
)"#
    )
}

fn data_wat(offset: u32) -> String {
    format!(
        r#"(module
  (memory 65536)
  (data (i32.const {offset}) "\01\02\03\04")
  (func (export "ld32") (param i32) (result i32) (i32.load (local.get 0))))"#
    )
}

fn scratch() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("synth-oracle-a64-4gib-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `synth compile` on `wasm` with `flags`; `Err(stderr)` on a refusal.
fn cli(wasm: &[u8], flags: &[&str]) -> Result<CompiledObject, String> {
    let dir = scratch();
    let input = dir.join("m.wasm");
    std::fs::write(&input, wasm).unwrap();
    let out = dir.join("m.o");
    let run = compile(&input, flags, &out).expect("synth runs");
    if !run.status.success() {
        return Err(run.stderr);
    }
    assert!(
        !run.stderr.contains("skipping function"),
        "{flags:?}: synth skipped a probe function:\n{}",
        run.stderr
    );
    let obj = run.object.expect("object parsed");
    assert_eq!(obj.machine, Machine::AArch64);
    assert!(
        obj.relocs.is_empty(),
        "the probe object carries relocations"
    );
    Ok(obj)
}

fn cli_ok(wasm: &[u8], flags: &[&str]) -> CompiledObject {
    cli(wasm, flags).unwrap_or_else(|e| panic!("{flags:?}: synth refused the probe:\n{e}"))
}

const DEFAULT: &[&str] = &["-b", "aarch64", "--all-exports"];
const PROTECTS: &[&str] = &["-b", "aarch64", "--all-exports", "--embedder-protects"];

/// The sparse image of memory 0: its first page and its last 64 KiB.
#[derive(Clone, PartialEq, Eq)]
struct Image {
    /// Byte size of the memory (`pages * 65536`).
    size: u64,
    low: Vec<u8>,
    high: Vec<u8>,
}

impl Image {
    fn seeded(pages: u32) -> Self {
        let pat = |n: usize, k: usize| (0..n).map(|i| (i * 29 + k) as u8).collect::<Vec<u8>>();
        Image {
            size: u64::from(pages) * 65536,
            low: pat(LOW, 3),
            high: pat(HIGH, 11),
        }
    }
    fn high_base(&self) -> u64 {
        self.size - HIGH as u64
    }
    fn byte(&mut self, addr: u64) -> &mut u8 {
        let hb = self.high_base();
        if addr < LOW as u64 {
            &mut self.low[addr as usize]
        } else if addr >= hb && addr < self.size {
            &mut self.high[(addr - hb) as usize]
        } else {
            panic!("probe address {addr:#x} is outside the mapped image")
        }
    }
    /// Little-endian, as wasm loads are.
    fn load(&mut self, addr: u64, n: u64) -> u64 {
        (0..n).fold(0, |v, i| v | u64::from(*self.byte(addr + i)) << (8 * i))
    }
    fn store(&mut self, addr: u64, n: u64, v: u64) {
        for i in 0..n {
            *self.byte(addr + i) = (v >> (8 * i)) as u8;
        }
    }
}

#[derive(Clone, Debug)]
enum Want {
    Value(WasmValue),
    Unit,
    /// Trap before any effect.
    Trap,
}

struct Case {
    export: &'static str,
    args: Vec<WasmValue>,
    want: Want,
    /// The memory after the call, by the spec.
    after: Image,
    /// Out of bounds with its first byte at exactly `x28 + size` (where
    /// `--embedder-protects` must fault on the unmapped page).
    fault_at_end: bool,
}

fn i32v(v: u32) -> WasmValue {
    WasmValue::I32(v)
}

/// The spec's outcome of each probe on a memory of `pages` pages, starting
/// from `Image::seeded(pages)`.
fn cases(pages: u32) -> Vec<Case> {
    let start = Image::seeded(pages);
    let size = start.size;
    // The last byte's address (0xFFFFFFFF for 4 GiB) as a wasm i32.
    let last = (size - 1) as u32;
    let mut out = Vec::new();
    let mut push = |export, args, want, after: Image, fault_at_end| {
        out.push(Case {
            export,
            args,
            want,
            after,
            fault_at_end,
        })
    };
    let same = || start.clone();
    let p = size / 65536;
    push("sz", vec![], Want::Value(i32v(p as u32)), same(), false);
    push(
        "grow",
        vec![i32v(0)],
        Want::Value(i32v(p as u32)),
        same(),
        false,
    );
    // A fixed buffer: growth fails (permitted, and required at 65536 pages).
    push(
        "grow",
        vec![i32v(1)],
        Want::Value(i32v(u32::MAX)),
        same(),
        false,
    );

    // Loads and stores of each width whose LAST byte is the memory's last.
    for (ld, st, n) in [
        ("ld8", "st8", 1u64),
        ("ld16", "st16", 2),
        ("ld32", "st32", 4),
        ("ld64", "st64", 8),
    ] {
        let a = last - (n as u32 - 1);
        let v = start.clone().load(u64::from(a), n);
        let val = |x: u64| {
            if n == 8 {
                WasmValue::I64(x)
            } else {
                i32v(x as u32)
            }
        };
        push(ld, vec![i32v(a)], Want::Value(val(v)), same(), false);
        let w = 0xA1B2_C3D4_E5F6_0718u64 & (u64::MAX >> (64 - 8 * n));
        let mut after = start.clone();
        after.store(u64::from(a), n, w);
        push(st, vec![i32v(a), val(w)], Want::Unit, after, false);
    }
    // offset=1 at the second-to-last byte reads the last byte.
    let v = start.clone().load(u64::from(last), 1);
    push(
        "ld8o1",
        vec![i32v(last - 1)],
        Want::Value(i32v(v as u32)),
        same(),
        false,
    );

    // One byte past: each traps, writing nothing.
    push("ld8o1", vec![i32v(last)], Want::Trap, same(), true);
    push("ld16", vec![i32v(last)], Want::Trap, same(), false);
    push("ld32", vec![i32v(last - 2)], Want::Trap, same(), false);
    push("ld32o4", vec![i32v(last - 3)], Want::Trap, same(), true);
    push("ld64", vec![i32v(last - 6)], Want::Trap, same(), false);
    push(
        "st16",
        vec![i32v(last), i32v(0xBEEF)],
        Want::Trap,
        same(),
        false,
    );
    push(
        "st32",
        vec![i32v(last - 2), i32v(7)],
        Want::Trap,
        same(),
        false,
    );
    push(
        "st64o8",
        vec![i32v(last - 7), WasmValue::I64(7)],
        Want::Trap,
        same(),
        true,
    );

    // Bulk ranges ending exactly at the end are admitted; one byte more traps
    // before anything is written.
    let top16 = u64::from(last) - 15;
    push(
        "fill",
        vec![i32v(last), i32v(9), i32v(0)],
        Want::Unit,
        same(),
        false,
    );
    let mut after = start.clone();
    for i in 0..16 {
        *after.byte(top16 + i) = 0x5A;
    }
    push(
        "fill",
        vec![i32v(top16 as u32), i32v(0x5A), i32v(16)],
        Want::Unit,
        after,
        false,
    );
    push(
        "fill",
        vec![i32v(top16 as u32), i32v(0x5A), i32v(17)],
        Want::Trap,
        same(),
        false,
    );
    let mut after = start.clone();
    for i in 0..16 {
        let b = *after.byte(i);
        *after.byte(top16 + i) = b;
    }
    push(
        "copy",
        vec![i32v(top16 as u32), i32v(0), i32v(16)],
        Want::Unit,
        after,
        false,
    );
    push(
        "copy",
        vec![i32v(top16 as u32), i32v(0), i32v(17)],
        Want::Trap,
        same(),
        false,
    );
    let mut after = start.clone();
    for i in 0..16 {
        let b = *after.byte(top16 + i);
        *after.byte(i) = b;
    }
    push(
        "copy",
        vec![i32v(0), i32v(top16 as u32), i32v(16)],
        Want::Unit,
        after,
        false,
    );
    push(
        "copy",
        vec![i32v(0), i32v(top16 as u32 + 1), i32v(16)],
        Want::Trap,
        same(),
        false,
    );
    out
}

fn cfg() -> EmuConfig {
    EmuConfig::new(Cpu::CortexA53)
}

/// One run with x28 at the sparse image; the outcome and the image after.
fn exec(
    obj: &CompiledObject,
    sig: &Signature,
    export: &str,
    args: &[WasmValue],
    img: &Image,
) -> (EmuOutcome, Option<u64>, Image) {
    let r = emulate::run_a64_regions(
        obj,
        export,
        sig,
        args,
        &cfg(),
        Some(&img.low),
        &[(MEM_BASE + img.high_base(), img.high.clone())],
    )
    .unwrap_or_else(|e| panic!("{export}: harness error {e:?}"));
    let after = Image {
        size: img.size,
        low: r.run.memory.clone().expect("memory read back"),
        high: r.regions[0].clone(),
    };
    (r.run.outcome, r.fault_addr, after)
}

/// How an out-of-bounds access must end on this object.
#[derive(Clone, Copy, PartialEq)]
enum Oob {
    /// The inline guard: `brk #0` before the access.
    Brk,
    /// `--embedder-protects`: the access itself faults on the unmapped page
    /// above the memory (the bulk ops keep their `brk` range check).
    Fault,
}

/// Run every case on `obj`; return one line per failure.
fn check(label: &str, wasm: &[u8], obj: &CompiledObject, pages: u32, oob: Oob) -> Vec<String> {
    let mut f = Vec::new();
    let start = Image::seeded(pages);
    for c in cases(pages) {
        let sig = export_signature(wasm, c.export).unwrap();
        let (out, fault, after) = exec(obj, &sig, c.export, &c.args, &start);
        let tag = format!("{label} {}{:x?}", c.export, c.args);
        let bulk = matches!(c.export, "fill" | "copy");
        let ok = match (&c.want, &out) {
            (Want::Value(v), EmuOutcome::Values(got)) => got == &vec![*v],
            (Want::Unit, EmuOutcome::Values(got)) => got.is_empty(),
            (Want::Trap, EmuOutcome::Trap { .. }) => oob == Oob::Brk || bulk,
            (Want::Trap, EmuOutcome::Illegal { .. }) => {
                oob == Oob::Fault
                    && !bulk
                    && fault.is_some_and(|a| a >= MEM_BASE + start.size - 8)
                    && (!c.fault_at_end || fault == Some(MEM_BASE + start.size))
            }
            _ => false,
        };
        // A faulting store may have written the mapped part of a straddling
        // access before the fault; every other case is compared byte for byte.
        let straddle = oob == Oob::Fault && matches!(c.want, Want::Trap) && !bulk;
        let mem_ok = after == c.after || straddle;
        // One line per failing CASE, so a count of lines is a count of cases.
        if !ok || !mem_ok {
            f.push(format!(
                "{tag}: wanted {:?}, got {out:?} (first unmapped access {fault:x?}){}",
                c.want,
                if mem_ok {
                    ""
                } else {
                    "; memory after the call is not the spec's"
                }
            ));
        }
    }
    f
}

fn report(label: &str, pages: u32, failures: &[String]) {
    for x in failures {
        eprintln!("aarch64 4 GiB #1826: {x}");
    }
    assert!(failures.is_empty(), "{label}: {} failures", failures.len());
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64 4gib-1826 {label}: {} cases match the spec on a {pages}-page memory",
        cases(pages).len()
    ));
}

fn wasm(pages: u32) -> Vec<u8> {
    wat::parse_str(wat(pages)).expect("probe WAT parses")
}

// rivet: verifies RQ-92-CLOSE1826
#[test]
fn the_cli_object_is_sized_to_the_whole_4_gib_1826() {
    let w = wasm(65536);
    let obj = cli_ok(&w, DEFAULT);
    report(
        "cli default",
        65536,
        &check("cli", &w, &obj, 65536, Oob::Brk),
    );
}

#[test]
fn the_library_compile_module_is_sized_to_the_whole_4_gib_1826() {
    // The library caller's shape: `linear_memory_bytes` from the decoded
    // module (saturated to u32::MAX for 4 GiB), `memory0_bytes` left unset.
    let module = decode_wasm_module(&wasm(65536)).unwrap();
    let (w, obj) = library(&CompileConfig {
        safety_bounds: SafetyBounds::Software,
        linear_memory_bytes: module.memory0().unwrap().initial_bytes(),
        ..CompileConfig::default()
    });
    report(
        "compile_module",
        65536,
        &check("compile_module", &w, &obj, 65536, Oob::Brk),
    );
}

#[test]
fn embedder_protects_accepts_a_4_gib_memory_1826() {
    let w = wasm(65536);
    let obj = cli(&w, PROTECTS)
        .unwrap_or_else(|e| panic!("--embedder-protects refused a 65536-page memory:\n{e}"));
    report(
        "embedder-protects",
        65536,
        &check("embedder-protects", &w, &obj, 65536, Oob::Fault),
    );
}

#[test]
fn a_data_segment_ships_and_one_reaching_the_last_byte_is_refused_1826() {
    // A segment in a 4 GiB memory ships: __synth_init_memory writes it.
    let w = wat::parse_str(data_wat(16)).unwrap();
    let obj = cli_ok(&w, DEFAULT);
    let mut img = Image::seeded(65536);
    img.high.fill(0);
    img.low.fill(0);
    let init = Signature {
        params: vec![ValType::I64],
        results: vec![],
    };
    let (out, _, after) = exec(
        &obj,
        &init,
        "__synth_init_memory",
        &[WasmValue::I64(MEM_BASE)],
        &img,
    );
    assert_eq!(out, EmuOutcome::Values(vec![]), "__synth_init_memory");
    let mut want = img.clone();
    want.store(16, 4, 0x0403_0201);
    assert!(
        after == want,
        "the initializer did not write exactly the segment"
    );
    let sig = export_signature(&w, "ld32").unwrap();
    let (out, _, _) = exec(&obj, &sig, "ld32", &[i32v(16)], &after);
    assert_eq!(out, EmuOutcome::Values(vec![i32v(0x0403_0201)]));

    // One reaching byte 0xFFFFFFFF is refused BY NAME on all three entry
    // paths: the read-back validator cannot index that byte. (Before #1826
    // the CLI refused it as "past memory 0's initial size of 4294967295
    // bytes", which is false, and compile_module as a "compiler bug".)
    let w = wat::parse_str(data_wat(0xFFFF_FFFC)).unwrap();
    let named = |e: &str| e.contains("#1826") && !e.contains("compiler bug");
    fn refusal<T>(r: Result<T, String>, path: &str) -> String {
        match r {
            Ok(_) => panic!("{path} accepted a segment reaching byte 0xFFFFFFFF"),
            Err(e) => e,
        }
    }
    let e = refusal(cli(&w, DEFAULT), "module path");
    assert!(named(&e), "module path: {e}");
    let e = refusal(
        cli(&w, &["-b", "aarch64", "--func-name", "ld32"]),
        "single-function path",
    );
    assert!(named(&e), "single-function path: {e}");
    let module = decode_wasm_module(&w).unwrap();
    let config = CompileConfig {
        safety_bounds: SafetyBounds::Software,
        linear_memory_bytes: module.memory0().unwrap().initial_bytes(),
        ..CompileConfig::default()
    };
    let e = refusal(
        AArch64Backend::new()
            .compile_module(&module, &config)
            .map_err(|e| e.to_string()),
        "compile_module",
    );
    assert!(named(&e), "compile_module: {e}");
    synth_oracle::oracle_line(
        "ORACLE aarch64 4gib-1826 data: a segment ships; one reaching byte 0xFFFFFFFF is refused by name on 3 paths",
    );
}

#[test]
fn the_single_function_path_is_sized_to_the_whole_4_gib_1826() {
    let w = wasm(65536);
    let all = cases(65536);
    let start = Image::seeded(65536);
    let mut n = 0;
    for export in ["sz", "ld8", "ld8o1", "fill"] {
        let obj = cli_ok(&w, &["-b", "aarch64", "--func-name", export]);
        let sig = export_signature(&w, export).unwrap();
        for c in all.iter().filter(|c| c.export == export) {
            let (out, _, after) = exec(&obj, &sig, export, &c.args, &start);
            let ok = match (&c.want, &out) {
                (Want::Value(v), EmuOutcome::Values(got)) => got == &vec![*v],
                (Want::Unit, EmuOutcome::Values(got)) => got.is_empty(),
                (Want::Trap, EmuOutcome::Trap { .. }) => true,
                _ => false,
            };
            assert!(
                ok && after == c.after,
                "--func-name {export}{:x?}: wanted {:?}, got {out:?}",
                c.args,
                c.want
            );
            n += 1;
        }
    }
    assert_eq!(n, 7, "case count moved");
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64 4gib-1826 single-function: {n} cases match the spec"
    ));
}

#[test]
fn a_65535_page_memory_is_unchanged_1826() {
    // Control: one page less is exactly representable in a u32 and behaved
    // correctly before #1826; it must still.
    let w = wasm(65535);
    let obj = cli_ok(&w, DEFAULT);
    report(
        "control",
        65535,
        &check("control", &w, &obj, 65535, Oob::Brk),
    );
}

/// `compile_module` on the 65536-page probe with `config`.
fn library(config: &CompileConfig) -> (Vec<u8>, CompiledObject) {
    let w = wasm(65536);
    let module = decode_wasm_module(&w).unwrap();
    let elf = AArch64Backend::new()
        .compile_module(&module, config)
        .unwrap_or_else(|e| panic!("compile_module refused the probe: {e}"))
        .elf
        .expect("compile_module returned an ELF");
    let obj = CompiledObject::parse_bytes(&PathBuf::from("lib.o"), &elf).unwrap();
    assert!(obj.relocs.is_empty());
    (w, obj)
}

#[test]
fn a_limit_one_byte_short_is_caught_1826() {
    // POTENCY: the pre-#1826 limit, 4294967295, supplied explicitly. Exactly
    // the cases that touch the memory's last byte (or report its size) must
    // fail: memory.size, grow(0), the 8 in-bounds loads and stores, the
    // offset=1 load of the last byte, and the 3 bulk ranges ending at 4 GiB.
    let (w, obj) = library(&CompileConfig {
        safety_bounds: SafetyBounds::Software,
        linear_memory_bytes: u32::MAX,
        memory0_bytes: Some(u64::from(u32::MAX)),
        ..CompileConfig::default()
    });
    let failures = check("short", &w, &obj, 65536, Oob::Brk);
    assert_eq!(
        failures.len(),
        14,
        "the one-byte-short limit is not caught exactly:\n{}",
        failures.join("\n")
    );
    synth_oracle::oracle_line(&format!(
        "ORACLE aarch64 4gib-1826 potency: a one-byte-short limit fails {} of {} cases",
        failures.len(),
        cases(65536).len()
    ));
}

#[test]
fn the_library_keeps_a_smaller_caller_figure_1826() {
    // Only the SATURATED reading (u32::MAX) of the module's own 4 GiB is
    // widened. A caller figure below it is taken at its word, as before.
    let (_, obj) = library(&CompileConfig {
        safety_bounds: SafetyBounds::Software,
        linear_memory_bytes: 65536,
        ..CompileConfig::default()
    });
    let w = wasm(65536);
    let sig = export_signature(&w, "sz").unwrap();
    let (out, _, _) = exec(&obj, &sig, "sz", &[], &Image::seeded(65536));
    assert_eq!(out, EmuOutcome::Values(vec![i32v(1)]));
    synth_oracle::oracle_line(
        "ORACLE aarch64 4gib-1826 library: a caller's 65536-byte figure stays 1 page",
    );
}
