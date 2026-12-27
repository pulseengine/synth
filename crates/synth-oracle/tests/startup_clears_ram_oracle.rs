// rivet: verifies RQ-93-CLEARRAM
//! Linear memory reads as zero after the shipped startup, whatever RAM held.
//!
//! The emulator fills RAM with `RAM_FILL` before the first boot. Every
//! self-contained Cortex-M image is booted through its own `Reset_Handler`;
//! then each byte of linear memory must be zero or the module's own data. A
//! warm reset must give the same memory after a call has written to it.
//!
//! Needs `--features exec`. `SYNTH` may name a prebuilt binary.

#![cfg(feature = "exec")]

use std::path::PathBuf;

use synth_oracle::compare::EmuOutcome;
use synth_oracle::emulate::Cpu;
use synth_oracle::image::{BootedImage, RAM_FILL};
use synth_oracle::oracle_line::oracle_line;
use synth_oracle::synth::compile;
use synth_oracle::value::{WasmValue, export_signature};

const FUNCS: &str = r#"
  (func (export "load") (param i32) (result i32) (i32.load (local.get 0)))
  (func (export "store") (param i32 i32) (result i32)
    (i32.store (local.get 0) (local.get 1)) (i32.load (local.get 0)))"#;
const DATA: &str = r#"(data (i32.const 16) "\11\22\33\44") (data (i32.const 41) "\55")"#;
const GLOBALS: &str = r#"(global $g (mut i32) (i32.const 0x01020304))
  (func (export "g") (result i32) (global.get $g))"#;

struct Module {
    name: &'static str,
    pages: u32,
    body: String,
    data: &'static [(usize, u8)],
}

fn modules() -> Vec<Module> {
    const D: &[(usize, u8)] = &[(16, 0x11), (17, 0x22), (18, 0x33), (19, 0x44), (41, 0x55)];
    vec![
        Module {
            name: "plain",
            pages: 1,
            body: FUNCS.into(),
            data: &[],
        },
        Module {
            name: "data",
            pages: 1,
            body: format!("{DATA}{FUNCS}"),
            data: D,
        },
        Module {
            name: "globals",
            pages: 1,
            body: format!("{GLOBALS}{FUNCS}"),
            data: &[],
        },
        Module {
            name: "large",
            pages: 3,
            body: FUNCS.into(),
            data: &[],
        },
        Module {
            name: "both",
            pages: 3,
            body: format!("{DATA}{GLOBALS}{FUNCS}"),
            data: D,
        },
    ]
}

/// Linear memory after a boot against zeros plus the module's data.
fn wrong_bytes(img: &BootedImage, m: &Module) -> Option<String> {
    let size = m.pages as usize * 65536;
    assert_eq!(
        img.contract.r10_linear_memory_size as usize, size,
        "{}",
        m.name
    );
    let mut want = vec![0u8; size];
    for &(at, v) in m.data {
        want[at] = v;
    }
    let Some(got) = img.booted_ram(img.contract.r11_linear_memory_base, size) else {
        return Some("the image's program headers do not reserve all of linear memory".into());
    };
    let bad = got.iter().zip(&want).filter(|(a, b)| a != b).count();
    let first = got.iter().zip(&want).position(|(a, b)| a != b)?;
    Some(format!(
        "{bad} of {size} bytes wrong, first at {first}: {:#04x}",
        got[first]
    ))
}

/// The startup must write nothing but linear memory, the globals table right
/// above it, and at most 64 bytes of stack: the rest still holds the pattern.
fn written_outside(img: &BootedImage, m: &Module) -> Option<String> {
    let (lo, ram) = img.all_booted_ram();
    let base = u64::from(img.contract.r11_linear_memory_base);
    let globals = if m.body.contains("(global") { 4 } else { 0 };
    let own = base..base + u64::from(m.pages) * 65536 + globals;
    let sp = u64::from(img.contract.sp);
    let at = ram.iter().enumerate().position(|(i, &b)| {
        let a = lo + i as u64;
        b != RAM_FILL && !own.contains(&a) && !(sp - 64..sp).contains(&a)
    })?;
    Some(format!("wrote outside its memory at {:#x}", lo + at as u64))
}

#[test]
fn linear_memory_is_zero_after_the_shipped_startup() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let (mut images, mut one_page_start, mut failures) = (0, 0, Vec::new());
    for m in &modules() {
        let wat = format!("(module (memory {}) {})", m.pages, m.body);
        let src = dir.join(format!("clear_{}.wat", m.name));
        std::fs::write(&src, &wat).unwrap();
        let wasm = wat::parse_str(&wat).unwrap();
        for (target, cpu, fpu) in [
            ("cortex-m3", Cpu::CortexM3, false),
            ("cortex-m4", Cpu::CortexM4, false),
            ("cortex-m4f", Cpu::CortexM4, true),
            ("cortex-m7dp", Cpu::CortexM7, true),
        ] {
            for low in [false, true] {
                for single in [false, true] {
                    // The single-function image refuses data segments (#758).
                    if single && !m.data.is_empty() {
                        continue;
                    }
                    let leg = format!("{} {target} low={low} single={single}", m.name);
                    let mut flags = vec!["--target", target, "--cortex-m"];
                    flags.extend(if single {
                        &["--func-name", "store"][..]
                    } else {
                        &["--all-exports"][..]
                    });
                    if low {
                        flags.extend(["--stack-layout", "low"]);
                    }
                    let out = dir.join(format!("{}.elf", leg.replace([' ', '='], "_")));
                    let run = compile(&src, &flags, &out).unwrap();
                    assert!(run.status.success(), "{leg}: {}", run.stderr);
                    let mut img = match BootedImage::boot(&out, cpu, fpu) {
                        Ok(img) => img,
                        Err(e) => {
                            failures.push(format!("{leg}: {e:?}"));
                            continue;
                        }
                    };
                    images += 1;
                    if m.name == "plain" && !low && !single && target == "cortex-m3" {
                        one_page_start = img.boot_instructions;
                    }
                    if let Some(e) = wrong_bytes(&img, m) {
                        failures.push(format!("{leg}: first start: {e}"));
                    }
                    if let Some(e) = written_outside(&img, m) {
                        failures.push(format!("{leg}: first start: {e}"));
                    }
                    // Dirty the first and the last word, then reset warm.
                    let sig = export_signature(&wasm, "store").unwrap();
                    let last = m.pages * 65536 - 4;
                    for at in [0, last] {
                        let args = [WasmValue::I32(at), WasmValue::I32(u32::MAX)];
                        let r = img.call("store", &sig, &args, 1000).unwrap();
                        if r.outcome != EmuOutcome::Values(vec![WasmValue::I32(u32::MAX)]) {
                            failures.push(format!("{leg}: store at {at}: {:?}", r.outcome));
                            continue;
                        }
                        img.warm_reset().unwrap_or_else(|e| panic!("{leg}: {e:?}"));
                        if let Some(e) = wrong_bytes(&img, m) {
                            failures.push(format!("{leg}: warm reset after {at}: {e}"));
                        }
                    }
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} failures:\n{}",
        failures.len(),
        failures.join("\n")
    );
    // Control: one pass of the clearing loop more or less must be seen. The
    // count is the start code's only MOVW R2, #2048.
    let elf = std::fs::read(dir.join("plain_cortex-m3_low_false_single_false.elf")).unwrap();
    let movw = [0x40, 0xF6, 0x00, 0x02];
    let found: Vec<_> = (0..elf.len() - 4)
        .filter(|&i| elf[i..i + 4] == movw)
        .collect();
    assert_eq!(found.len(), 1, "the loop count of a one-page image");
    let one_page = &modules()[0];
    for (count, over) in [
        ([0x40, 0xF6, 0x01, 0x02], true),
        ([0x40, 0xF2, 0xFF, 0x72], false),
    ] {
        let mut bad = elf.clone();
        bad[found[0]..found[0] + 4].copy_from_slice(&count);
        let img = BootedImage::boot_bytes(&bad, Cpu::CortexM3, false).unwrap();
        assert_eq!(written_outside(&img, one_page).is_some(), over);
        assert_eq!(wrong_bytes(&img, one_page).is_some(), !over);
    }
    assert_eq!(images, 64);
    // 2,048 passes of 4 instructions, plus the setup.
    assert!(
        (8192..8292).contains(&one_page_start),
        "a one-page image starts in {one_page_start} instructions"
    );
    oracle_line(&format!(
        "ORACLE startup-clears-ram: {images} images, RAM filled with {RAM_FILL:#04x}, \
         linear memory right after 1 start and 2 warm resets each; \
         a one-page image starts in {one_page_start} instructions"
    ));
}
