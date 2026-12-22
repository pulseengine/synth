// rivet: verifies RQ-93-STACKPEAK
//! `--emit-stack-depth` against the stack the code really uses (#1341).
//!
//! One module per core, with an export per operator of the lists below that
//! the core has a lowering for: integers, loads, stores and bulk memory on
//! cortex-m3, f32 too on cortex-m4f, f64 too on cortex-m7dp, and on cortex-m0
//! only the i32 operators it supports. Two more exports put a pushing operator
//! behind an early return and behind a call. Every export runs under unicorn with the
//! lowest SP recorded, and the reported bound must not be below it. Every
//! export must also GET a bound: a refusal is a finding here, since none of
//! these functions has recursion, an indirect call or an external callee.
//!
//! The i64 division, rotate and popcnt expansions push registers and pop them
//! again. The op-level walk this replaced counted them as 0 bytes (up to 48
//! short) and refused every float operator.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::collections::BTreeMap;
use std::path::PathBuf;

use synth_oracle::compare::EmuOutcome;
use synth_oracle::emulate::Cpu;
use synth_oracle::hosted::{HostConfig, Hosted};
use synth_oracle::oracle_line::oracle_line;
use synth_oracle::reference::Imports;
use synth_oracle::synth::{CompiledObject, compile};
use synth_oracle::value::WasmValue::{self, I32, I64};

const I32_BIN: &str = "add sub mul and or xor shl shr_s shr_u rotl rotr div_s div_u rem_s rem_u \
                       eq ne lt_s lt_u le_s le_u gt_s gt_u ge_s ge_u";
const I32_UN: &str = "clz ctz popcnt eqz extend8_s extend16_s";
const I64_UN: &str = "clz ctz popcnt extend8_s extend16_s extend32_s";
const F_BIN: &str = "add sub mul div min max copysign";
const F_UN: &str = "abs neg sqrt ceil floor trunc nearest";
const F_CMP: &str = "eq ne lt le gt ge";

/// `name|params|body` of the single-precision operators outside the families.
const F32_ONE: &str = "\
f32_load|i32|(result i32) (i32.reinterpret_f32 (f32.load (local.get 0)))
f32_store|i32 i32|(f32.store (local.get 0) (f32.reinterpret_i32 (local.get 1)))
f32_trunc_i32_s|i32|(result i32) (i32.trunc_f32_s (f32.convert_i32_s (local.get 0)))
f32_trunc_i32_u|i32|(result i32) (i32.trunc_f32_u (f32.convert_i32_s (local.get 0)))";

/// The same for double precision.
const F64_ONE: &str = "\
f64_load|i32|(result i64) (i64.reinterpret_f64 (f64.load (local.get 0)))
f64_store|i32 i64|(f64.store (local.get 0) (f64.reinterpret_i64 (local.get 1)))
f64_trunc_i32_s|i32|(result i32) (i32.trunc_f64_s (f64.convert_i32_s (local.get 0)))
f64_trunc_i32_u|i32|(result i32) (i32.trunc_f64_u (f64.convert_i32_s (local.get 0)))
promote|i32|(result i64) (i64.reinterpret_f64 (f64.promote_f32 (f32.reinterpret_i32 (local.get 0))))
demote|i64|(result i32) (i32.reinterpret_f32 (f32.demote_f64 (f64.reinterpret_i64 (local.get 0))))
f64_convert_i64_s|i64|(result i64) (i64.reinterpret_f64 (f64.convert_i64_s (local.get 0)))
f64_convert_i64_u|i64|(result i64) (i64.reinterpret_f64 (f64.convert_i64_u (local.get 0)))
i64_trunc_sat_f64_s|i64|(result i64) (i64.trunc_sat_f64_s (f64.reinterpret_i64 (local.get 0)))
i64_trunc_sat_f64_u|i64|(result i64) (i64.trunc_sat_f64_u (f64.reinterpret_i64 (local.get 0)))";

/// Between i64 and f32. cortex-m7dp has them inline. cortex-m4f calls a runtime
/// routine outside the object (`__aeabi_l2f`), so there they must be refused.
const I64_F32: &str = "\
f32_convert_i64_s|i64|(result i32) (i32.reinterpret_f32 (f32.convert_i64_s (local.get 0)))
f32_convert_i64_u|i64|(result i32) (i32.reinterpret_f32 (f32.convert_i64_u (local.get 0)))
i64_trunc_sat_f32_s|i32|(result i64) (i64.trunc_sat_f32_s (f32.reinterpret_i32 (local.get 0)))
i64_trunc_sat_f32_u|i32|(result i64) (i64.trunc_sat_f32_u (f32.reinterpret_i32 (local.get 0)))";

/// Loads and stores of linear memory, per integer type and width.
const LOADS: &str = "i32.load i32.load8_s i32.load8_u i32.load16_s i32.load16_u \
                     i64.load i64.load8_s i64.load8_u i64.load16_s i64.load16_u \
                     i64.load32_s i64.load32_u";
const STORES: &str = "i32.store i32.store8 i32.store16 \
                      i64.store i64.store8 i64.store16 i64.store32";

/// `(name, params, body)`: every export takes integers and returns one value.
type Func = (String, &'static str, String);

fn i32_funcs() -> Vec<Func> {
    let mut v = Vec::new();
    for o in I32_BIN.split_whitespace() {
        let b = format!("(result i32) (i32.{o} (local.get 0) (local.get 1))");
        v.push((format!("i32_{o}"), "i32 i32", b));
    }
    for o in I32_UN.split_whitespace() {
        let b = format!("(result i32) (i32.{o} (local.get 0))");
        v.push((format!("i32_{o}"), "i32", b));
    }
    v
}

fn memory_funcs() -> Vec<Func> {
    let load = |o: &str| {
        let b = format!("(result {}) ({o} (local.get 0))", &o[..3]);
        (o.replace('.', "_"), "i32", b)
    };
    let store = |o: &str| {
        let p = if o.starts_with("i32") {
            "i32 i32"
        } else {
            "i32 i64"
        };
        let b = format!("({o} (local.get 0) (local.get 1))");
        (o.replace('.', "_"), p, b)
    };
    LOADS
        .split_whitespace()
        .map(load)
        .chain(STORES.split_whitespace().map(store))
        .collect()
}

fn listed(list: &'static str) -> Vec<Func> {
    list.lines()
        .map(|l| {
            let mut f = l.split('|');
            let (n, p, b) = (f.next(), f.next(), f.next());
            (n.unwrap().to_string(), p.unwrap(), b.unwrap().to_string())
        })
        .collect()
}

fn i64_funcs() -> Vec<Func> {
    let mut v = Vec::new();
    for o in I32_BIN.split_whitespace() {
        let cmp = o.starts_with("eq") || o == "ne" || ["lt", "le", "gt", "ge"].contains(&&o[..2]);
        let ty = if cmp { "i32" } else { "i64" };
        let b = format!("(result {ty}) (i64.{o} (local.get 0) (local.get 1))");
        v.push((format!("i64_{o}"), "i64 i64", b));
    }
    for o in I64_UN.split_whitespace() {
        let b = format!("(result i64) (i64.{o} (local.get 0))");
        v.push((format!("i64_{o}"), "i64", b));
    }
    let mut one = |n: &str, p, b: &str| v.push((n.to_string(), p, b.to_string()));
    one("i64_eqz", "i64", "(result i32) (i64.eqz (local.get 0))");
    one("wrap", "i64", "(result i32) (i32.wrap_i64 (local.get 0))");
    one(
        "ext_s",
        "i32",
        "(result i64) (i64.extend_i32_s (local.get 0))",
    );
    one(
        "ext_u",
        "i32",
        "(result i64) (i64.extend_i32_u (local.get 0))",
    );
    one("size", "i32", "(result i32) (memory.size)");
    one("grow", "i32", "(result i32) (memory.grow (i32.const 0))");
    one(
        "fill",
        "i32 i32",
        "(memory.fill (local.get 0) (local.get 1) (i32.const 33))",
    );
    one(
        "copy",
        "i32 i32",
        "(memory.copy (local.get 0) (local.get 1) (i32.const 33))",
    );
    // The pushing operator sits BEHIND an epilogue in the emitted stream.
    one(
        "early_return",
        "i64 i64",
        "(result i64) (if (i64.eqz (local.get 1)) (then (return (i64.const 1)))) \
         (i64.rem_s (local.get 0) (local.get 1))",
    );
    // ... and at the bottom of a call chain.
    one(
        "through_a_call",
        "i64 i64",
        "(result i64) (i64.add (local.get 0) (call $i64_div_s (local.get 0) (local.get 1)))",
    );
    v
}

fn float_funcs(ty: &str, int: &'static str, skip: &[&str]) -> Vec<Func> {
    let arg = |i: u32| format!("({ty}.reinterpret_{int} (local.get {i}))");
    let two: &'static str = if int == "i32" { "i32 i32" } else { "i64 i64" };
    let mut v = Vec::new();
    for o in F_BIN.split_whitespace().filter(|o| !skip.contains(o)) {
        let b = format!(
            "(result {int}) ({int}.reinterpret_{ty} ({ty}.{o} {} {}))",
            arg(0),
            arg(1)
        );
        v.push((format!("{ty}_{o}"), two, b));
    }
    for o in F_UN.split_whitespace().filter(|o| !skip.contains(o)) {
        let b = format!(
            "(result {int}) ({int}.reinterpret_{ty} ({ty}.{o} {}))",
            arg(0)
        );
        v.push((format!("{ty}_{o}"), int, b));
    }
    for o in F_CMP.split_whitespace() {
        let b = format!("(result i32) ({ty}.{o} {} {})", arg(0), arg(1));
        v.push((format!("{ty}_{o}"), two, b));
    }
    for s in ["s", "u"] {
        let b =
            format!("(result {int}) ({int}.reinterpret_{ty} ({ty}.convert_i32_{s} (local.get 0)))");
        v.push((format!("{ty}_convert_{s}"), "i32", b));
        let b = format!("(result i32) (i32.trunc_sat_{ty}_{s} {})", arg(0));
        v.push((format!("{ty}_trunc_sat_{s}"), int, b));
    }
    v
}

fn module(funcs: &[Func]) -> String {
    let mut m = String::from("(module (memory (export \"memory\") 1)\n");
    for (n, p, b) in funcs {
        m.push_str(&format!("  (func ${n} (export \"{n}\") (param {p}) {b})\n"));
    }
    m.push(')');
    m
}

/// Argument vectors: in-bounds addresses, both division paths, every sign.
fn vectors(params: &str) -> Vec<Vec<WasmValue>> {
    let a64 = [100i64, -7, i64::MAX, 0x1234_5678_9ABC_DEF0];
    let b64 = [7i64, -3, 0x1_0000_0001, 63];
    match params {
        "i32" => vec![vec![I32(0)], vec![I32(64)], vec![I32(255)]],
        "i32 i32" => vec![vec![I32(64), I32(7)], vec![I32(256), I32(0x101)]],
        "i32 i64" => vec![vec![I32(64), I64(u64::MAX)]],
        "i64" => a64
            .iter()
            .chain(&b64)
            .map(|v| vec![I64(*v as u64)])
            .collect(),
        "i64 i64" => a64
            .iter()
            .flat_map(|a| b64.iter().map(|b| vec![I64(*a as u64), I64(*b as u64)]))
            .collect(),
        p => panic!("no vectors for {p}"),
    }
}

/// Compile one module of `funcs`: its wasm, its object and the report by export.
fn compiled(
    target: &str,
    funcs: &[Func],
) -> (Vec<u8>, CompiledObject, BTreeMap<String, serde_json::Value>) {
    let wasm = wat::parse_str(module(funcs)).expect("WAT parses");
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "stack-depth-ops-{target}-{}-{}",
        funcs.len(),
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let (input, out) = (dir.join("m.wasm"), dir.join("m.o"));
    std::fs::write(&input, &wasm).unwrap();
    let flags = [
        "--target",
        target,
        "--relocatable",
        "--all-exports",
        "--emit-stack-depth",
    ];
    let run = compile(&input, &flags, &out).expect("synth runs");
    assert!(run.status.success(), "{target}: {}", run.stderr);
    let sidecar = std::fs::read_to_string(dir.join("m.o.stack.json")).expect("the sidecar");
    let report: serde_json::Value = serde_json::from_str(&sidecar).unwrap();
    let by_export = report["exports"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| (e["name"].as_str().unwrap().to_string(), e.clone()))
        .collect();
    (wasm, run.object.expect("object parsed"), by_export)
}

#[test]
fn no_operator_uses_more_stack_than_reported() {
    // f32.{min,max,ceil,floor,trunc,nearest} have no lowering on ARM (#1285).
    let mut f32s = float_funcs(
        "f32",
        "i32",
        &["min", "max", "ceil", "floor", "trunc", "nearest"],
    );
    f32s.extend(listed(F32_ONE));
    let mut f64s = float_funcs("f64", "i64", &[]);
    f64s.extend(listed(F64_ONE));
    f64s.extend(listed(I64_F32));
    let all = |extra: &[Func]| {
        let mut v = i32_funcs();
        v.extend(i64_funcs());
        v.extend(memory_funcs());
        v.extend_from_slice(extra);
        v
    };
    let both: Vec<Func> = f32s.iter().chain(&f64s).cloned().collect();
    // Every i32 operator with an ARMv6-M rule: the rest are refused by name
    // (#1301), and so are i64 and linear memory.
    let no_v6m = "div_s div_u rem_s rem_u clz ctz popcnt";
    let m0: Vec<Func> = i32_funcs()
        .into_iter()
        .filter(|(n, ..)| !no_v6m.split(' ').any(|o| *n == format!("i32_{o}")))
        .collect();
    let legs: [(&str, Cpu, Vec<Func>); 4] = [
        ("cortex-m0", Cpu::CortexM0, m0),
        ("cortex-m3", Cpu::CortexM3, all(&[])),
        ("cortex-m4f", Cpu::CortexM4F, all(&f32s)),
        ("cortex-m7dp", Cpu::CortexM7F, all(&both)),
    ];
    let mut findings = Vec::new();
    let (mut exports, mut runs, mut worst_slack) = (0usize, 0usize, 0u64);
    for (target, cpu, funcs) in legs {
        let (wasm, obj, reported) = compiled(target, &funcs);
        let cfg = HostConfig::new(cpu, 0x2000_0000);
        let mut image = Hosted::link(&obj, &wasm, &Imports::default(), &cfg).expect("links");
        for (name, params, _) in &funcs {
            exports += 1;
            let entry = &reported[name.as_str()];
            let Some(bound) = entry["bytes"].as_u64() else {
                findings.push(format!("{target} {name}: no bound, {}", entry["reason"]));
                continue;
            };
            let mut peak = 0;
            let mut argv = vectors(params);
            if name == "early_return" {
                argv.push(vec![I64(5), I64(0)]); // the return itself
            }
            for args in argv {
                let r = image.call(name, &args).expect("runs");
                assert!(
                    matches!(r.outcome, EmuOutcome::Values(_)),
                    "{target} {name}{args:?}: {:?}",
                    r.outcome
                );
                peak = peak.max(r.peak_stack);
                runs += 1;
            }
            if peak > bound {
                findings.push(format!("{target} {name}: reported {bound}, used {peak}"));
            } else {
                worst_slack = worst_slack.max(bound - peak);
            }
        }
    }
    // A call that leaves the object has no bound, however small the caller.
    let (_, _, outside) = compiled("cortex-m4f", &listed(I64_F32));
    assert_eq!(outside.len(), 4);
    for (name, e) in &outside {
        if e["reason"] != "external-call" {
            findings.push(format!("cortex-m4f {name} calls out of the object: {e}"));
        }
    }
    assert!(
        findings.is_empty(),
        "{} of {exports} exports:\n{}",
        findings.len(),
        findings.join("\n")
    );
    // The deepest path of each of these functions is taken, so the bound is
    // exact here. In general it can be above the peak: it adds a callee to a
    // push that is already popped at the call, and it counts dead code.
    assert_eq!(worst_slack, 0, "a bound is above every executed peak");
    oracle_line(&format!(
        "ORACLE stack-depth-1341: {exports} exports, {runs} runs, 0 above the reported depth"
    ));
}
