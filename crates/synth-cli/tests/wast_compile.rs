//! Integration tests: compile every WAST file through synth and verify ELF output.
//!
//! This tests the full pipeline: WAST → parse → decode → instruction select → encode → ELF.
//! Each WAST file in tests/wast/ is compiled with --all-exports --cortex-m.

use std::path::{Path, PathBuf};
use std::process::Command;

/// Locate the `synth` binary. See the identical note in
/// `async_intrinsics_gate.rs`: walking up from `current_exe()` only works for
/// the plain `target/debug/deps/<test>` layout, and silently produces a
/// nonexistent path under `cargo llvm-cov` (where the test binary lives at
/// `target/llvm-cov-target/debug/build/synth-cli/<hash>/out/<test>`). Every
/// test in this file then failed on a MISSING BINARY rather than on what it
/// asserts, which is why `Code Coverage` was red repo-wide while the required
/// `Test` job — same assertions, plain layout — stayed green.
///
/// `CARGO_BIN_EXE_<name>` is the thing Cargo actually sets for integration
/// tests, and it is layout-independent by construction.
// #977 RQ-59-FRESHNESS: nothing here parses an artifact until the artifact is
// proven to be THIS invocation's output — see `artifact_guard`. Unique-per-
// call output paths + the guarded read close the stale-artifact direction
// (this file's .exists() checks only ever covered the missing-file half).
mod artifact_guard;

fn synth_binary() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_synth"))
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn wast_dir() -> PathBuf {
    workspace_root().join("tests").join("wast")
}

/// Compile a single WAST file and assert success
fn compile_wast(wast_file: &Path) -> Vec<u8> {
    let stem = wast_file.file_stem().unwrap().to_str().unwrap();
    // #977: unique per call + remove-first + status/exists/non-empty guards —
    // a stale ELF at a fixed path must never be parsed as this run's.
    let output = artifact_guard::unique_artifact(&format!("synth_test_{stem}"), "elf");

    let mut cmd = Command::new(synth_binary());
    cmd.args([
        "compile",
        wast_file.to_str().unwrap(),
        "--all-exports",
        "--cortex-m",
        "-o",
        output.to_str().unwrap(),
    ]);
    let data =
        artifact_guard::compile_bytes_or_panic(&mut cmd, &output, &wast_file.display().to_string());
    assert!(data.len() > 52, "ELF file too small: {} bytes", data.len());
    assert_eq!(&data[0..4], b"\x7fELF", "Not a valid ELF file");

    // Check it's ARM (e_machine = 0x28 = 40)
    assert_eq!(data[18], 0x28, "Not an ARM ELF (e_machine)");

    data
}

// --- Individual WAST file compile tests ---

#[test]
fn compile_i32_arithmetic() {
    compile_wast(&wast_dir().join("i32_arithmetic.wast"));
}

#[test]
fn compile_i32_compare() {
    compile_wast(&wast_dir().join("i32_compare.wast"));
}

#[test]
fn compile_i32_eq_simple() {
    compile_wast(&wast_dir().join("i32_eq_simple.wast"));
}

#[test]
fn compile_i32_shift() {
    compile_wast(&wast_dir().join("i32_shift.wast"));
}

#[test]
fn compile_i32_rotate() {
    compile_wast(&wast_dir().join("i32_rotate.wast"));
}

#[test]
fn compile_i32_bitcount() {
    compile_wast(&wast_dir().join("i32_bitcount.wast"));
}

#[test]
fn compile_i32_div() {
    compile_wast(&wast_dir().join("i32_div.wast"));
}

#[test]
fn compile_i32_rem() {
    compile_wast(&wast_dir().join("i32_rem.wast"));
}

#[test]
fn compile_i32_memory() {
    compile_wast(&wast_dir().join("i32_memory.wast"));
}

#[test]
fn compile_control_select() {
    compile_wast(&wast_dir().join("control_select.wast"));
}

#[test]
fn compile_control_if() {
    compile_wast(&wast_dir().join("control_if.wast"));
}

#[test]
fn compile_control_loop() {
    compile_wast(&wast_dir().join("control_loop.wast"));
}

#[test]
fn compile_control_nested_select() {
    compile_wast(&wast_dir().join("control_nested_select.wast"));
}

#[test]
fn compile_control_br_if_select() {
    compile_wast(&wast_dir().join("control_br_if_select.wast"));
}

#[test]
fn compile_control_nested_loop() {
    compile_wast(&wast_dir().join("control_nested_loop.wast"));
}

#[test]
fn compile_control_factorial() {
    compile_wast(&wast_dir().join("control_factorial.wast"));
}

#[test]
fn compile_control_loop_if() {
    compile_wast(&wast_dir().join("control_loop_if.wast"));
}

#[test]
fn compile_i64_arithmetic() {
    compile_wast(&wast_dir().join("i64_arithmetic.wast"));
}

#[test]
fn compile_i64_compare() {
    compile_wast(&wast_dir().join("i64_compare.wast"));
}

#[test]
fn compile_i64_shift() {
    compile_wast(&wast_dir().join("i64_shift.wast"));
}

#[test]
fn compile_i64_mul() {
    compile_wast(&wast_dir().join("i64_mul.wast"));
}

#[test]
fn compile_i64_div() {
    compile_wast(&wast_dir().join("i64_div.wast"));
}

/// M3 Static Linking PoC: compile a WAT module with an import and verify
/// that the output is a relocatable ELF with:
///   - ET_REL file type
///   - the import as an undefined symbol under its bare field name (`log`),
///     and NO `__meld_dispatch_import` (#1699: that fallback is gone)
///   - .rel.text section with R_ARM_CALL relocations
///   - .meld_import_table metadata section
///   - call_log function symbol
#[test]
fn compile_import_call_produces_relocatable_elf() {
    let wat = workspace_root()
        .join("tests")
        .join("integration")
        .join("import_call.wat");

    assert!(wat.exists(), "import_call.wat not found: {}", wat.display());

    let output = artifact_guard::unique_artifact("synth_test_import_call", "o");

    let result = Command::new(synth_binary())
        .args([
            "compile",
            wat.to_str().unwrap(),
            "--no-optimize",
            "-o",
            output.to_str().unwrap(),
        ])
        .output()
        .expect("Failed to run synth binary");

    let stdout = String::from_utf8_lossy(&result.stdout);
    let stderr = String::from_utf8_lossy(&result.stderr);

    assert!(
        result.status.success(),
        "synth compile failed:\nstdout: {}\nstderr: {}",
        stdout,
        stderr,
    );

    let data = artifact_guard::read_artifact(&output).unwrap_or_else(|e| panic!("{e}"));

    // ELF magic
    assert_eq!(&data[0..4], b"\x7fELF", "Not a valid ELF file");

    // 32-bit, little-endian
    assert_eq!(data[4], 1, "Expected 32-bit ELF");
    assert_eq!(data[5], 1, "Expected little-endian ELF");

    // ET_REL (e_type = 1, at offset 16, 2 bytes LE)
    let e_type = u16::from_le_bytes([data[16], data[17]]);
    assert_eq!(e_type, 1, "Expected ET_REL (1), got {}", e_type);

    // ARM architecture (e_machine = 0x28 at offset 18)
    assert_eq!(data[18], 0x28, "Expected ARM architecture");

    // #1699: the import is called directly; no dispatch symbol anywhere.
    let meld_sym = b"__meld_dispatch_import";
    let has_meld_sym = data
        .windows(meld_sym.len())
        .any(|w| w == meld_sym.as_slice());
    assert!(
        !has_meld_sym,
        "__meld_dispatch_import must not appear in the object"
    );
    // The import's own symbol: `log`, NUL-delimited in the string table (so
    // this is not the tail of `call_log`).
    assert!(
        data.windows(5).any(|w| w == b"\0log\0"),
        "undefined symbol `log` not found in ELF"
    );

    // Check that call_log function name is in the string table
    let call_log = b"call_log";
    let has_call_log = data
        .windows(call_log.len())
        .any(|w| w == call_log.as_slice());
    assert!(has_call_log, "call_log function symbol not found in ELF");

    // Check for .rel.text section name
    let rel_text = b".rel.text";
    let has_rel_text = data
        .windows(rel_text.len())
        .any(|w| w == rel_text.as_slice());
    assert!(has_rel_text, ".rel.text section not found in ELF");

    // Check for .meld_import_table section name
    let import_table = b".meld_import_table";
    let has_import_table = data
        .windows(import_table.len())
        .any(|w| w == import_table.as_slice());
    assert!(
        has_import_table,
        ".meld_import_table section not found in ELF"
    );

    // Check that the import metadata contains "env" and "log"
    let has_env = data.windows(3).any(|w| w == b"env");
    assert!(has_env, "Import module name 'env' not found in metadata");

    // Verify stdout mentions relocations
    assert!(
        stdout.contains("Relocations:") || stdout.contains("relocatable"),
        "Output should mention relocations:\n{}",
        stdout
    );
}

/// PR #86 patch coverage: --relocatable flag must force ET_REL output even
/// when the wasm has no imports (so no implicit relocations would be
/// emitted). Uses an existing import-free WAST file from the suite.
#[test]
fn compile_with_relocatable_flag_forces_et_rel() {
    let wast_file = wast_dir().join("i32_arithmetic.wast");
    assert!(wast_file.exists(), "i32_arithmetic.wast missing");
    let output = artifact_guard::unique_artifact("synth_test_relocatable", "o");

    let result = Command::new(synth_binary())
        .args([
            "compile",
            wast_file.to_str().unwrap(),
            "--all-exports",
            "--cortex-m",
            "--relocatable",
            "-o",
            output.to_str().unwrap(),
        ])
        .output()
        .expect("Failed to run synth binary");

    let stderr = String::from_utf8_lossy(&result.stderr);
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success(),
        "synth compile --relocatable failed:\nstdout: {}\nstderr: {}",
        stdout,
        stderr,
    );
    assert!(output.exists(), "output not created");

    let data = artifact_guard::read_artifact(&output).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(&data[0..4], b"\x7fELF", "not an ELF");
    // ET_REL == 1
    let e_type = u16::from_le_bytes([data[16], data[17]]);
    assert_eq!(
        e_type, 1,
        "--relocatable should produce ET_REL (1), got {}",
        e_type
    );
}

/// PR #86 patch coverage: without --relocatable, an import-free wasm should
/// still produce ET_EXEC. This is the negative case to make sure we haven't
/// silently changed default behaviour.
#[test]
fn compile_without_relocatable_flag_produces_et_exec_for_no_imports() {
    let wast_file = wast_dir().join("i32_arithmetic.wast");
    let output = artifact_guard::unique_artifact("synth_test_no_relocatable", "elf");

    let result = Command::new(synth_binary())
        .args([
            "compile",
            wast_file.to_str().unwrap(),
            "--all-exports",
            "--cortex-m",
            "-o",
            output.to_str().unwrap(),
        ])
        .output()
        .expect("Failed to run synth binary");

    assert!(
        result.status.success(),
        "default compile (no --relocatable) failed: stderr={}",
        String::from_utf8_lossy(&result.stderr),
    );
    let data = artifact_guard::read_artifact(&output).unwrap_or_else(|e| panic!("{e}"));
    let e_type = u16::from_le_bytes([data[16], data[17]]);
    assert_eq!(
        e_type, 2,
        "default (no --relocatable, no imports) should be ET_EXEC (2)"
    );
}

/// Verify that all expected WAST files exist (catch typos/renames)
#[test]
fn all_wast_files_present() {
    let dir = wast_dir();
    assert!(
        dir.exists(),
        "WAST test directory missing: {}",
        dir.display()
    );

    let files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| e.ok())
        .filter(|e| e.path().extension().is_some_and(|ext| ext == "wast"))
        .collect();

    assert!(
        files.len() >= 20,
        "Expected at least 20 WAST files, found {}",
        files.len()
    );
}

/// Regression test for #167: a module with an INTERNAL call (no imports)
/// must compile to a relocatable object whose internal call carries an
/// `R_ARM_THM_CALL` relocation against the callee's `func_{index}` symbol —
/// i.e. it is actually linkable. Before the fix, internal calls produced
/// neither a relocation nor a `func_N` symbol (the object was non-linkable:
/// the call was a `bl #0` placeholder branching to a garbage address).
#[test]
fn compile_internal_call_is_linkable_167() {
    use object::{Object, ObjectSection, ObjectSymbol};

    let wat = workspace_root()
        .join("tests")
        .join("integration")
        .join("internal_call.wat");
    assert!(
        wat.exists(),
        "internal_call.wat not found: {}",
        wat.display()
    );

    let output = artifact_guard::unique_artifact("synth_test_internal_call", "o");
    let result = Command::new(synth_binary())
        .args([
            "compile",
            wat.to_str().unwrap(),
            "--target",
            "cortex-m4f",
            "--all-exports",
            "--relocatable",
            "-o",
            output.to_str().unwrap(),
        ])
        .output()
        .expect("Failed to run synth binary");
    assert!(
        result.status.success(),
        "synth compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr),
    );

    let data = artifact_guard::read_artifact(&output).unwrap_or_else(|e| panic!("{e}"));
    let elf = object::File::parse(&*data).expect("parse ARM ELF object");

    // A `func_0` symbol must be defined so internal `BL func_0` resolves.
    let has_func_sym = elf.symbols().any(|s| s.name() == Ok("func_0"));
    assert!(
        has_func_sym,
        "internal call target symbol `func_0` not defined in the object (#167)"
    );

    // The internal call must carry an R_ARM_THM_CALL (10) relocation — NOT
    // R_ARM_CALL (28, ARM mode), and not be absent entirely.
    const R_ARM_THM_CALL: u32 = 10;
    let mut thm_call_relocs = 0usize;
    for section in elf.sections() {
        for (_off, reloc) in section.relocations() {
            if let object::RelocationFlags::Elf { r_type } = reloc.flags()
                && r_type.0 == R_ARM_THM_CALL
            {
                thm_call_relocs += 1;
            }
        }
    }
    assert!(
        thm_call_relocs >= 1,
        "expected at least one R_ARM_THM_CALL relocation for the internal call (#167), found {}",
        thm_call_relocs
    );

    // #174: the BL placeholder must carry a -4 addend (`ff f7 fe ff`, the bytes
    // gas emits for a relocatable `bl`) so the relocation nets to S, not S+4.
    // A 0xF800 placeholder (`00 f0 00 f8`) would land one instruction late.
    let text = elf
        .section_by_name(".text")
        .and_then(|s| s.data().ok())
        .expect(".text section");
    let correct_placeholder = [0xFF, 0xF7, 0xFE, 0xFF];
    let bad_placeholder = [0x00, 0xF0, 0x00, 0xF8];
    assert!(
        text.windows(4).any(|w| w == correct_placeholder),
        "compiled .text must contain the -4 BL placeholder ff f7 fe ff (#174)"
    );
    assert!(
        !text.windows(4).any(|w| w == bad_placeholder),
        "compiled .text must not contain the S+4 BL placeholder 00 f0 00 f8 (#174)"
    );

    let _ = std::fs::remove_file(&output);
}

/// Regression test for #173: a call to a wasm IMPORT must relocate against the
/// import's field name (e.g. `host_fn`), so the object resolves against a real
/// host that defines that symbol — NOT a generic `func_N` the host never
/// defines. synth knows the name (it logs it); it must reach the symbol table.
#[test]
fn compile_import_call_uses_field_name_173() {
    use object::{Object, ObjectSymbol};

    let wat = workspace_root()
        .join("tests")
        .join("integration")
        .join("import_field_name.wat");
    assert!(
        wat.exists(),
        "import_field_name.wat not found: {}",
        wat.display()
    );

    let output = artifact_guard::unique_artifact("synth_test_import_field_name", "o");
    let result = Command::new(synth_binary())
        .args([
            "compile",
            wat.to_str().unwrap(),
            "--target",
            "cortex-m4f",
            "--all-exports",
            "--relocatable",
            "-o",
            output.to_str().unwrap(),
        ])
        .output()
        .expect("Failed to run synth binary");
    assert!(
        result.status.success(),
        "synth compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr),
    );

    let data = artifact_guard::read_artifact(&output).unwrap_or_else(|e| panic!("{e}"));
    let elf = object::File::parse(&*data).expect("parse ARM ELF object");

    // The import's field name must be an UNDEFINED symbol the host resolves.
    let has_field_name = elf
        .symbols()
        .any(|s| s.name() == Ok("host_fn") && s.is_undefined());
    assert!(
        has_field_name,
        "import call must produce an undefined symbol named after the wasm field (`host_fn`) (#173)"
    );

    // And it must NOT name the import as a generic `func_0`.
    let has_generic_import_label = elf
        .symbols()
        .any(|s| s.name() == Ok("func_0") && s.is_undefined());
    assert!(
        !has_generic_import_label,
        "import call must not be left as a generic `func_0` symbol (#173)"
    );

    let _ = std::fs::remove_file(&output);
}

/// Regression test for #178/#180: the optimized (default) path miscompiled a
/// pointer-param `i32.load` — the `add ip, ip, r0` that forms `base + operand`
/// was emitted as the corrupt 16-bit `adds r4, r5, r1` (bytes `6c 18`), because
/// the Thumb encoder used the 16-bit ADD form for the high register R12,
/// overflowing its 3-bit fields and dropping the address operand. Root-cause was
/// the encoder (fixed: high regs → 32-bit ADD.W), NOT a fixed-address fold. The
/// optimized output is now correct AND keeps optimizing (it is no longer
/// declined to `select_with_stack`), so it legitimately differs from
/// `--no-optimize` in instruction selection while computing the same address.
///
/// NOTE (#197): this exercises the optimized path, which is now used only for
/// NON-relocatable (ET_EXEC) output. `--relocatable` deliberately routes to the
/// direct fp-relative selector instead (see
/// `relocatable_pointer_deref_uses_fp_base_197` below), because the optimized
/// path materializes an absolute SRAM base (`0x20000100`) that is valid for a
/// bare-metal binary at a known address but wrong for a host-linked object.
#[test]
fn pointer_deref_optimized_uses_address_operand_178_180() {
    use object::{Object, ObjectSection};

    let wat = workspace_root()
        .join("tests")
        .join("integration")
        .join("ptr_deref.wat");
    assert!(wat.exists(), "ptr_deref.wat not found: {}", wat.display());

    let out = artifact_guard::unique_artifact("synth_ptr_opt", "o");
    let result = Command::new(synth_binary())
        .args([
            "compile",
            wat.to_str().unwrap(),
            "--target",
            "cortex-m4f",
            "--all-exports",
            // Off by default (RQ-93-OPTOFF), and never used with --relocatable.
            "--optimize",
            "-o",
            out.to_str().unwrap(),
        ])
        .output()
        .expect("run synth");
    assert!(
        result.status.success(),
        "compile failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    let data = artifact_guard::read_artifact(&out).unwrap_or_else(|e| panic!("{e}"));
    let elf = object::File::parse(&*data).expect("parse ELF");
    let text = elf
        .section_by_name(".text")
        .and_then(|s| s.data().ok())
        .expect(".text")
        .to_vec();
    let _ = std::fs::remove_file(&out);

    // The bug signature: corrupt 16-bit `adds r4, r5, r1` = 0x186C = bytes 6C 18.
    // Must be absent — the high-register base+addr ADD must not truncate.
    let corrupt_adds = [0x6c, 0x18];
    assert!(
        !text.windows(2).any(|w| w == corrupt_adds),
        "optimized .text contains the corrupt 16-bit ADDS (operand dropped) — #178/#180 regressed"
    );

    // The fix signature: 32-bit `add.w ip, ip, rN` = EB0C 0Cmm = bytes 0C EB ?? 0C.
    // The address operand is folded into the base via R12, so this must appear.
    let has_add_w_ip = text
        .windows(4)
        .any(|w| w[0] == 0x0c && w[1] == 0xeb && w[3] == 0x0c);
    assert!(
        has_add_w_ip,
        "optimized .text must contain `add.w ip, ip, rN` (base + address operand) — #180"
    );
}

/// Regression test for #197: a `--relocatable` (host-link ET_REL) pointer-param
/// `i32.load` must compute its address fp-relative — the host supplies the
/// linear-memory base in `fp` (R11) at runtime — NOT via the optimized path's
/// absolute `0x20000100` base. gale's `z_impl` read `sem->count` from
/// `0x20000100 + clobbered-r0`; the absolute base is the root of that miscompile
/// for relocatable output. After #197, `--relocatable` uses the direct selector,
/// which addresses memory through `fp`.
#[test]
fn relocatable_pointer_deref_uses_fp_base_197() {
    use object::{Object, ObjectSection};

    let wat = workspace_root()
        .join("tests")
        .join("integration")
        .join("ptr_deref.wat");
    assert!(wat.exists(), "ptr_deref.wat not found: {}", wat.display());

    let out = artifact_guard::unique_artifact("synth_ptr_rel_197", "o");
    let result = Command::new(synth_binary())
        .args([
            "compile",
            wat.to_str().unwrap(),
            "--target",
            "cortex-m4f",
            "--all-exports",
            "--relocatable",
            "-o",
            out.to_str().unwrap(),
        ])
        .output()
        .expect("run synth");
    assert!(
        result.status.success(),
        "relocatable compile failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    let data = artifact_guard::read_artifact(&out).unwrap_or_else(|e| panic!("{e}"));
    let elf = object::File::parse(&*data).expect("parse ELF");
    let text = elf
        .section_by_name(".text")
        .and_then(|s| s.data().ok())
        .expect(".text")
        .to_vec();
    let _ = std::fs::remove_file(&out);

    // The optimized path's absolute base is `movt ip, #0x2000` (high half of
    // 0x20000100): Thumb `MOVT R12,#0x2000` = F2C2 0C00 = bytes C2 F2 00 0C.
    // It must be ABSENT — relocatable output addresses memory via fp, not an
    // absolute SRAM constant.
    let has_movt_ip_2000 = text
        .windows(4)
        .any(|w| w[0] == 0xc2 && w[1] == 0xf2 && w[2] == 0x00 && w[3] == 0x0c);
    assert!(
        !has_movt_ip_2000,
        "#197: relocatable .text must NOT materialize the absolute 0x20000100 base (MOVT ip,#0x2000)"
    );
}

/// Regression test for #202: a conditional branch that skips a 32-bit Thumb-2
/// instruction must target an instruction boundary, not the middle of it.
///
/// `select_with_stack` emits `if`/`else` branches as label placeholders; before
/// the byte-accurate resolution pass they encoded as `beq #0` and, when a 32-bit
/// `movw`/`movt` sat in the skipped block, landed mid-instruction → UsageFault
/// on the NUCLEO-G474RE (gale's on-target failure). This decodes every Thumb
/// 16-bit `B<cond>`/`B.N` in `.text` and asserts its target is a valid
/// instruction boundary.
#[test]
fn relocatable_conditional_branch_targets_instruction_boundary_202() {
    use object::{Object, ObjectSection};

    let wat = workspace_root()
        .join("tests")
        .join("integration")
        .join("branch_over_32bit.wat");
    assert!(wat.exists(), "fixture not found: {}", wat.display());

    let out = artifact_guard::unique_artifact("synth_br32_202", "o");
    let result = Command::new(synth_binary())
        .args([
            "compile",
            wat.to_str().unwrap(),
            "--target",
            "cortex-m4f",
            "--all-exports",
            "--relocatable",
            "-o",
            out.to_str().unwrap(),
        ])
        .output()
        .expect("run synth");
    assert!(
        result.status.success(),
        "compile failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    let data = artifact_guard::read_artifact(&out).unwrap_or_else(|e| panic!("{e}"));
    let elf = object::File::parse(&*data).expect("parse ELF");
    let text = elf
        .section_by_name(".text")
        .and_then(|s| s.data().ok())
        .expect(".text")
        .to_vec();
    let _ = std::fs::remove_file(&out);

    // First pass: walk the halfword stream and record every instruction-start
    // byte offset, distinguishing 16- from 32-bit Thumb-2 (top 5 bits of the
    // first halfword are 0b11101/0b11110/0b11111 for 32-bit).
    let hw: Vec<u16> = text
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&c| u16::from_le_bytes(c))
        .collect();
    let mut boundaries: std::collections::HashSet<i32> = std::collections::HashSet::new();
    let mut branches: Vec<(i32, i32)> = Vec::new(); // (byte_addr, halfword imm)
    let (mut i, mut addr) = (0usize, 0i32);
    while i < hw.len() {
        boundaries.insert(addr);
        let h = hw[i];
        let is32 = matches!(h >> 11, 0b11101..=0b11111);
        if !is32 && (h & 0xF000) == 0xD000 && (h & 0x0F00) != 0x0F00 {
            // 16-bit B<cond> (excludes 0xDF = SVC / 0xDE = UDF via the !=0xF00 guard)
            let imm8 = (h & 0xFF) as i8 as i32; // sign-extend
            branches.push((addr, imm8));
        } else if !is32 && (h & 0xF800) == 0xE000 {
            // 16-bit unconditional B.N
            let imm11 = (((h & 0x7FF) as i32) << 21) >> 21; // sign-extend 11-bit
            branches.push((addr, imm11));
        }
        if is32 && i + 1 < hw.len() {
            i += 2;
            addr += 4;
        } else {
            i += 1;
            addr += 2;
        }
    }
    boundaries.insert(addr);

    assert!(
        !branches.is_empty(),
        "#202: fixture should emit at least one conditional/unconditional branch"
    );
    for (baddr, imm) in branches {
        let target = baddr + 4 + 2 * imm;
        assert!(
            boundaries.contains(&target),
            "#202: branch at 0x{baddr:x} targets 0x{target:x}, which is NOT an instruction \
             boundary (lands mid-instruction → UsageFault)"
        );
    }
}

/// Decode a Thumb-2 `BL` (two little-endian halfwords at `text[off..off+4]`)
/// and return its branch target address, given the BL's own address `bl_addr`.
/// Thumb BL: `target = (bl_addr + 4) + signed_offset`, the inverse of the
/// encoder in main.rs. Used to assert the patched displacement (#170).
fn decode_thumb_bl_target(text: &[u8], off: usize, bl_addr: u32) -> u32 {
    let hw1 = u16::from_le_bytes([text[off], text[off + 1]]) as u32;
    let hw2 = u16::from_le_bytes([text[off + 2], text[off + 3]]) as u32;
    let s = (hw1 >> 10) & 1;
    let imm10 = hw1 & 0x3FF;
    let j1 = (hw2 >> 13) & 1;
    let j2 = (hw2 >> 11) & 1;
    let imm11 = hw2 & 0x7FF;
    let i1 = 1 - (j1 ^ s);
    let i2 = 1 - (j2 ^ s);
    // Reassemble the 25-bit signed offset (in bytes): S:I1:I2:imm10:imm11:0.
    let mut off_bytes: i32 =
        ((s << 24) | (i1 << 23) | (i2 << 22) | (imm10 << 12) | (imm11 << 1)) as i32;
    // Sign-extend from bit 24.
    if s == 1 {
        off_bytes |= !0i32 << 25;
    }
    ((bl_addr as i64) + 4 + (off_bytes as i64)) as u32
}

/// Regression test for #170: a STANDALONE `--cortex-m` executable has no
/// linker, so its internal `BL func_N` calls must be patched in place rather
/// than left as `bl #0` placeholders with a dangling R_ARM_THM_CALL relocation
/// (which would otherwise stay a `bl <self>` branching to garbage). This module
/// has only an internal call (no imports), so `--cortex-m` must yield an
/// ET_EXEC whose patched BL targets the callee's ENTRY address — not entry+4
/// (the symbol+4 off-by-one-instruction class of bug from #174).
#[test]
fn compile_standalone_internal_call_resolves_bl_170() {
    use object::{Object, ObjectSection, ObjectSymbol};

    let wat = workspace_root()
        .join("tests")
        .join("integration")
        .join("internal_call.wat");
    assert!(
        wat.exists(),
        "internal_call.wat not found: {}",
        wat.display()
    );

    let output = artifact_guard::unique_artifact("synth_test_standalone_internal_call", "elf");
    let result = Command::new(synth_binary())
        .args([
            "compile",
            wat.to_str().unwrap(),
            "--target",
            "cortex-m4f",
            "--all-exports",
            "--cortex-m",
            "-o",
            output.to_str().unwrap(),
        ])
        .output()
        .expect("Failed to run synth binary");
    assert!(
        result.status.success(),
        "synth compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr),
    );

    let data = artifact_guard::read_artifact(&output).unwrap_or_else(|e| panic!("{e}"));

    // No linker is involved: this must be a standalone executable (ET_EXEC = 2),
    // NOT a relocatable object (ET_REL = 1).
    let e_type = u16::from_le_bytes([data[16], data[17]]);
    assert_eq!(
        e_type, 2,
        "standalone --cortex-m internal-call module must be ET_EXEC (2), got {} (#170)",
        e_type
    );

    let elf = object::File::parse(&*data).expect("parse ARM ELF executable");

    // The standalone executable must NOT carry leftover relocations — they would
    // be unresolvable with no linker. The call is patched directly instead.
    const R_ARM_THM_CALL: u32 = 10;
    let mut thm_call_relocs = 0usize;
    for section in elf.sections() {
        for (_off, reloc) in section.relocations() {
            if let object::RelocationFlags::Elf { r_type } = reloc.flags()
                && r_type.0 == R_ARM_THM_CALL
            {
                thm_call_relocs += 1;
            }
        }
    }
    assert_eq!(
        thm_call_relocs, 0,
        "standalone executable must not retain R_ARM_THM_CALL relocations (#170)"
    );

    // Resolve callee/caller addresses from the symbol table. Cortex-M function
    // symbols carry the Thumb state bit (value = addr | 1); strip it to get the
    // even instruction address.
    let callee_addr = elf
        .symbols()
        .find(|s| s.name() == Ok("callee"))
        .map(|s| s.address() as u32 & !1)
        .expect("callee symbol");
    let caller_addr = elf
        .symbols()
        .find(|s| s.name() == Ok("caller"))
        .map(|s| s.address() as u32 & !1)
        .expect("caller symbol");

    // The .text section is loaded at its sh_addr; locate the BL within the
    // caller. The BL is no longer the caller's first instruction: since #188 a
    // call-containing function gets a prologue + caller-saved-preservation
    // scratch frame ahead of the `bl`. So scan the caller's bytes for the
    // 32-bit Thumb BL (hw1 in 0xF000..=0xF7FF, hw2 & 0xF800 == 0xF800); the
    // caller does only i32 arithmetic around the call, so no MOVW/STR.W 32-bit
    // op in 0xF0xx range collides with it.
    let text_sec = elf.section_by_name(".text").expect(".text section");
    let text_addr = text_sec.address() as u32;
    let text = text_sec.data().expect(".text data");

    let caller_off = (caller_addr - text_addr) as usize;
    let mut bl_off = None;
    let mut o = caller_off;
    while o + 4 <= text.len() {
        let hw1 = u16::from_le_bytes([text[o], text[o + 1]]);
        let hw2 = u16::from_le_bytes([text[o + 2], text[o + 3]]);
        if (0xF000..=0xF7FF).contains(&hw1) && (hw2 & 0xF800) == 0xF800 {
            bl_off = Some(o);
            break;
        }
        o += 2;
    }
    let bl_off = bl_off.expect("no Thumb BL found in caller (#170)");
    let bl_addr = text_addr + bl_off as u32;
    // Sanity: the patched BL must not be the relocatable self-branch placeholder
    // `f7ff fffe` (bytes ff f7 fe ff), which would mean it was never resolved.
    let placeholder = [0xFF, 0xF7, 0xFE, 0xFF];
    assert_ne!(
        &text[bl_off..bl_off + 4],
        &placeholder,
        "internal BL left as unresolved self-branch placeholder (#170)"
    );

    let target = decode_thumb_bl_target(text, bl_off, bl_addr);

    // The decoded BL target must equal the callee's ENTRY address (symbol value
    // has the Thumb bit stripped by `object`), NOT callee+4 (#174).
    assert_eq!(
        target, callee_addr,
        "patched BL target 0x{:08x} must equal callee entry 0x{:08x}, not callee+4 (#170/#174)",
        target, callee_addr
    );

    let _ = std::fs::remove_file(&output);
}

/// #977 RQ-59-FRESHNESS — the SILENT-direction demonstration for the
/// conformance batch (this file's helper + its nine inline sites).
///
/// This file's historical `.exists()` checks only ever covered the
/// missing-file half. Prove the OTHER half: a planted VALID ELF (minted by
/// this file's own compile shape) passes every structural check the old
/// shape ran — parses, ARM e_machine, ELF magic — so a stale artifact WOULD
/// have re-confirmed a previous run's conformance as this run's. Then fail
/// the compile at that path and require the guard to refuse AND to leave
/// nothing behind.
#[test]
fn freshness_guard_refuses_stale_conformance_artifact_977() {
    // 1. Mint genuine bytes with this file's own (guarded) compile shape.
    let good = compile_wast(&wast_dir().join("i32_arithmetic.wast"));

    // 2. Plant them, and prove the OLD shape would have passed on them.
    let planted_at = artifact_guard::unique_artifact("wast_stale_planted", "elf");
    std::fs::write(&planted_at, &good).expect("plant the stale artifact");
    let stale = std::fs::read(&planted_at).expect("read planted");
    assert_eq!(
        &stale[0..4],
        b"\x7fELF",
        "planted artifact passes the magic check"
    );
    assert_eq!(
        stale[18], 0x28,
        "planted artifact passes the ARM e_machine check"
    );

    // 3. A FAILING compile aimed at that exact path (nonexistent input).
    let missing = wast_dir().join("does_not_exist_977.wast");
    let mut cmd = Command::new(synth_binary());
    cmd.args([
        "compile",
        missing.to_str().unwrap(),
        "--all-exports",
        "--cortex-m",
        "-o",
        planted_at.to_str().unwrap(),
    ]);
    let err = artifact_guard::compile_artifact(&mut cmd, &planted_at)
        .expect_err("REFUSAL REQUIRED: a failed compile must not return last run's bytes");

    // 4. The refusal names the compile, not the parser — and nothing is left.
    assert!(
        err.contains("synth compile FAILED"),
        "the refusal must name the compile failure, got: {err}"
    );
    assert!(
        !err.contains("file magic"),
        "and must not surface as a parse error, got: {err}"
    );
    assert!(
        !planted_at.exists(),
        "the stale artifact must be GONE — left in place, a later reader picks it up"
    );
}

/// The merge has no types for a called import, so the high half of an i64
/// result was lost at exit 0. Such a call refuses the merge; the same module
/// alone, a call with i32 types, and an unused i64 import still compile.
// rivet: verifies RQ-93-WASTWIDECALL
#[test]
fn the_merge_refuses_a_call_to_an_import_that_returns_i64() {
    const OTHER: &str = r#"(module (import "e" "k" (func))
        (func (export "g") (param i32) (result i32) (local.get 0)))"#;
    let module = |import: &str, body: &str| {
        format!(
            r#"(module (import "e" "h" (func $h {import}))
                 (func (export "f") (param i32) (result i32) {body}))"#
        )
    };
    let high_half = "(i32.wrap_i64 (i64.shr_u (call $h) (i64.const 32)))";
    let wide = module("(result i64)", high_half);
    for target in ["cortex-m3", "cortex-m4f", "cortex-m7dp", "cortex-r5"] {
        let run = |text: &str| {
            let input = artifact_guard::unique_artifact("wide_import", "wast");
            let output = artifact_guard::unique_artifact("wide_import", "o");
            std::fs::write(&input, text).unwrap();
            let out = Command::new(synth_binary())
                .arg("compile")
                .arg(&input)
                .args(["--target", target, "--all-exports", "--relocatable", "-o"])
                .arg(&output)
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
            assert_eq!(out.status.success(), output.exists(), "{stderr}");
            (out.status.success(), stderr)
        };
        for order in [format!("{wide}\n{OTHER}"), format!("{OTHER}\n{wide}")] {
            let (ok, stderr) = run(&order);
            assert!(
                !ok,
                "{target}: a merged call to an import that returns i64 compiled"
            );
            assert!(
                stderr.contains("call 1 imported function(s) that return i64"),
                "{target}: {stderr}"
            );
        }
        for good in [
            wide.clone(),
            format!(
                "{}\n{OTHER}",
                module("(param i32) (result i32)", "(call $h (local.get 0))")
            ),
            format!("{}\n{OTHER}", module("(result i64)", "(local.get 0)")),
        ] {
            let (ok, stderr) = run(&good);
            assert!(ok, "{target}: {good}\n{stderr}");
        }
    }
}
