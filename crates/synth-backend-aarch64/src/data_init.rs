//! v0.92 plan B step 2 — memory 0's active data segments on AArch64.
//!
//! # What the object carries
//!
//! A module with active data segments on memory 0 gets ONE extra `.text`
//! entry, appended after every function (and after the funcref table), so no
//! existing `.text` offset moves and a data-free module's object is
//! byte-identical to before:
//!
//! ```text
//!   __synth_init_memory:      (GLOBAL STT_FUNC; LOCAL label __synth_data_init)
//!     24 instructions         the record walker below
//!     u32 LE  records_len     byte length of what follows
//!     records                 synth_core::static_data_addr::pack_segment_records
//! ```
//!
//! The records are the SAME format RV32 ships as `.wasm_data` (#798):
//! `[u32 off][u32 len][len bytes][0..3 pad]` per segment, in DECLARATION
//! order. The walker copies each record to `base + off` in record order, so a
//! later segment overwrites an earlier one where they overlap — wasm's
//! instantiation order, preserved by the copy order rather than by a packed
//! image.
//!
//! # The entry point: `void __synth_init_memory(uint8_t *base)`
//!
//! The base arrives in **x0**, not x28. The embedder calls it ONCE, on a
//! zero-filled region of at least memory 0's declared size, before any export
//! runs. Why x0:
//!
//! - it is an ordinary AAPCS64 C function — a host calls it straight after
//!   `mmap`/`malloc` with no shim, before (or without) whatever x28 discipline
//!   it uses for exports (`-ffixed-x28` or a trampoline);
//! - it adds no new timing obligation to x28 ("set before the first EXPORT
//!   runs" stays exactly the contract);
//! - it touches only x0-x6 (caller-saved), no stack, no callee-saved register,
//!   so it is AAPCS64-clean by construction.
//!
//! # Why the blob lives inside the function
//!
//! The walker reaches its records with a plain `adr` (PC-relative, ±1 MiB —
//! the records start right after the 96-byte code, so the reach is never in
//! question) — no relocation. That keeps one shape for every aarch64 driver:
//! the module path, the Backend API (`compile_module`), the single-function
//! wrapper (which emits no `.rela.text`), ELF and Mach-O alike. A separate
//! data symbol would need an `adrp`/`add` relocation pair, and in Mach-O two
//! atoms the linker is free to separate. The section is `.text`: read-only at
//! run time, which is all the records need.
//!
//! # What is refused, at compile time
//!
//! A segment whose `off + len` exceeds memory 0's initial size: wasm
//! instantiation of that module FAILS, so there is no instance to compile —
//! refused rather than emitted to write past the region. This holds under
//! every `--safety-bounds` mode (the initializer carries no run-time check;
//! nothing it does is a wasm access that could trap). Non-constant offsets,
//! offsets that are not a single `i32.const`, and segments on memory k > 0 are
//! refused by the drivers before this module is reached.
//!
//! # VCR-VER-003: the emitted blob is READ BACK
//!
//! [`plan`] does not trust its own packing: it decodes the `adr` in the body it
//! built, follows it to the records, reconstructs the image they serve with
//! the shared [`served_image_from_records`] and checks it with
//! [`validate_served_image`] against the declared segments (later-wins), and
//! checks the served extent against the memory size. Any disagreement is a
//! hard compile error.

use synth_core::static_data_addr::{
    DataSegment, ImageVerdict, pack_segment_records, served_image_from_records,
    validate_served_image,
};

use crate::elf::ElfFunction;
use crate::encoder as enc;

/// The GLOBAL symbol the embedder calls: `void __synth_init_memory(uint8_t *base)`.
pub const INIT_MEMORY_SYMBOL: &str = "__synth_init_memory";

/// The LOCAL in-object label of the same entry (`symbols[0]` of an
/// [`ElfFunction`] is LOCAL by the #1180 rule; the embedder-facing name is the
/// GLOBAL alias after it).
pub const INIT_LABEL_SYMBOL: &str = "__synth_data_init";

/// The record walker, in instructions. Its last word is `ret`; the
/// `records_len` word follows it.
pub const WALKER_WORDS: usize = 24;

/// The walker, as words. `x0` = base (preserved), `x1` = record pointer,
/// `x2` = end of records, `x3` = destination, `x4` = bytes left, `x5` = next
/// record, `x6` = mask, then the byte in flight. Every word is checked against
/// clang (`tests::walker_matches_clang`).
fn walker() -> Vec<u32> {
    let code = vec![
        // 0: x1 = &records_len (the word right after this code).
        enc::adr(1, (WALKER_WORDS * 4) as i32),
        // 1-3: x2 = records_len; x1 = first record; x2 = end of records.
        enc::ldr_w(2, 1, 0),
        enc::add_imm64(1, 1, 4),
        enc::add64(2, 1, 2),
        // 4 rec: while x1 < x2
        enc::cmp64(1, 2),
        enc::bcond(enc::Cond::Hs, 18), // -> 23 done
        // 6-7: off, len (zero-extended by the w-form loads).
        enc::ldr_w(3, 1, 0),
        enc::ldr_w(4, 1, 1),
        // 8: dst = base + uxtw(off).
        enc::add_ext_uxtw(3, 0, 3),
        // 9: src = the record's bytes.
        enc::add_imm64(1, 1, 8),
        // 10-13: next = src + ((len + 3) & !3) — the record's 4-align pad.
        enc::add_imm64(5, 4, 3),
        enc::movz(6, 3),
        enc::bic64(5, 5, 6),
        enc::add64(5, 1, 5),
        // 14 byte: while len != 0, copy one byte.
        enc::cbz(4, 7), // -> 21 next
        enc::ldrb(6, 1, 0),
        enc::strb(6, 3, 0),
        enc::add_imm64(1, 1, 1),
        enc::add_imm64(3, 3, 1),
        enc::sub_imm64(4, 4, 1),
        enc::b_uncond(-6), // -> 14 byte
        // 21 next:
        enc::mov_reg64(1, 5),
        enc::b_uncond(-18), // -> 4 rec
        // 23 done:
        enc::ret(),
    ];
    debug_assert_eq!(code.len(), WALKER_WORDS);
    code
}

/// Plan memory 0's initializer, or refuse.
///
/// `segments` is `DecodedModule::data_segments` (memory 0, constant offset,
/// declaration order); `memory0_bytes` is memory 0's initial size in bytes.
/// `Ok(None)` when there are no segments (no entry is emitted — byte
/// identity). `Ok(Some(f))` is the `.text` entry to append LAST.
pub fn plan(
    segments: &[(u32, Vec<u8>)],
    memory0_bytes: u64,
) -> Result<Option<ElfFunction>, String> {
    if segments.is_empty() {
        return Ok(None);
    }
    for (k, (off, bytes)) in segments.iter().enumerate() {
        let end = u64::from(*off) + bytes.len() as u64;
        if end > memory0_bytes {
            return Err(format!(
                "active data segment {k} writes {} byte(s) at offset {off} \
                 (end {end}), past memory 0's initial size of {memory0_bytes} \
                 bytes — wasm instantiation of this module fails, so there is \
                 no instance to compile; refusing rather than emitting an \
                 initializer that writes out of bounds (#851)",
                bytes.len()
            ));
        }
        // #1826: a 65536-page memory is 2^32 bytes, so a segment may end AT
        // 2^32. The VCR-VER-003 read-back below rebuilds the served image as
        // a u32-indexed byte array (`served_image_from_records`), which cannot
        // hold byte 0xFFFFFFFF, so it would report a "compiler bug" that is
        // not one. Refused by name instead: unvalidated records are not shipped.
        if end > u64::from(u32::MAX) {
            return Err(format!(
                "active data segment {k} writes {} byte(s) at offset {off}, ending \
                 at byte 0xFFFFFFFF of a 4 GiB memory; the read-back check of the \
                 emitted records (VCR-VER-003) indexes memory with a u32 and cannot \
                 represent that byte, so the initializer cannot be validated; \
                 refusing (#1826)",
                bytes.len()
            ));
        }
    }
    let segs: Vec<DataSegment> = segments
        .iter()
        .map(|(off, bytes)| DataSegment {
            linmem_off: *off,
            bytes: bytes.clone(),
        })
        .collect();
    let records = pack_segment_records(&segs);
    let records_len = u32::try_from(records.len()).map_err(|_| {
        format!(
            "the data-segment records are {} bytes, more than the initializer's \
             u32 length word can describe; refusing (#851)",
            records.len()
        )
    })?;
    let mut body: Vec<u8> = walker().iter().flat_map(|w| w.to_le_bytes()).collect();
    body.extend_from_slice(&records_len.to_le_bytes());
    body.extend_from_slice(&records);

    validate_body(&body, &segs, memory0_bytes)?;
    Ok(Some(ElfFunction::code(
        vec![
            INIT_LABEL_SYMBOL.to_string(),
            INIT_MEMORY_SYMBOL.to_string(),
        ],
        body,
        Vec::new(),
    )))
}

/// The records an emitted initializer body serves: decode the `adr` at word 0
/// (the walker's only route to its data), read the length word it points at,
/// and return the record bytes after it. `None` when word 0 is not an
/// `adr x1, #imm` with a forward, in-body, 4-aligned target, or the length
/// word overruns the body.
pub fn read_back_records(body: &[u8]) -> Option<&[u8]> {
    let w0 = u32::from_le_bytes(body.get(0..4)?.try_into().ok()?);
    // `adr x1`: bit 31 = 0, bits [28:24] = 0b10000, rd = 1.
    if w0 & 0x9F00_001F != 0x1000_0001 {
        return None;
    }
    let immlo = (w0 >> 29) & 0x3;
    let immhi = (w0 >> 5) & 0x7_FFFF;
    let imm = ((immhi << 2) | immlo) as usize;
    if imm & 0x10_0000 != 0 || !imm.is_multiple_of(4) {
        return None; // backward or misaligned: never what `plan` emits
    }
    let len = u32::from_le_bytes(body.get(imm..imm + 4)?.try_into().ok()?) as usize;
    let start = imm + 4;
    let records = body.get(start..start.checked_add(len)?)?;
    // Nothing may follow the records: the body ends where they end.
    (start + len == body.len()).then_some(records)
}

/// The VCR-VER-003 read-back gate over an emitted body.
fn validate_body(body: &[u8], segs: &[DataSegment], memory0_bytes: u64) -> Result<(), String> {
    let records = read_back_records(body).ok_or_else(|| {
        "VCR-VER-003: the emitted aarch64 data initializer does not lead to a \
         well-formed record blob — compiler bug in the initializer layout"
            .to_string()
    })?;
    let served = served_image_from_records(records).ok_or_else(|| {
        "VCR-VER-003: the emitted aarch64 data-segment records failed to parse \
         back — compiler bug in the record packing"
            .to_string()
    })?;
    if served.len() as u64 > memory0_bytes {
        return Err(format!(
            "VCR-VER-003: the emitted aarch64 data-segment records reach byte {} \
             of a {memory0_bytes}-byte memory 0 — compiler bug",
            served.len()
        ));
    }
    if let ImageVerdict::Mismatch(m) = validate_served_image(segs, &served) {
        return Err(format!(
            "VCR-VER-003: the emitted aarch64 data-segment records serve {} \
             byte(s) that disagree with the runtime linear-memory image \
             (first: {}) — compiler bug in the record packing",
            m.len(),
            m[0].describe()
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `clang -target aarch64-linux-gnu` on the walker written as assembly
    /// (`cbz w4` — the length is a zero-extended u32).
    const CLANG: [u32; WALKER_WORDS] = [
        0x1000_0301, // adr  x1, blob (+0x60)
        0xB940_0022, // ldr  w2, [x1]
        0x9100_1021, // add  x1, x1, #4
        0x8B02_0022, // add  x2, x1, x2
        0xEB02_003F, // cmp  x1, x2
        0x5400_0242, // b.hs done
        0xB940_0023, // ldr  w3, [x1]
        0xB940_0424, // ldr  w4, [x1, #4]
        0x8B23_4003, // add  x3, x0, w3, uxtw
        0x9100_2021, // add  x1, x1, #8
        0x9100_0C85, // add  x5, x4, #3
        0x5280_0066, // mov  w6, #3
        0x8A26_00A5, // bic  x5, x5, x6
        0x8B05_0025, // add  x5, x1, x5
        0x3400_00E4, // cbz  w4, next
        0x3940_0026, // ldrb w6, [x1]
        0x3900_0066, // strb w6, [x3]
        0x9100_0421, // add  x1, x1, #1
        0x9100_0463, // add  x3, x3, #1
        0xD100_0484, // sub  x4, x4, #1
        0x17FF_FFFA, // b    byte
        0xAA05_03E1, // mov  x1, x5
        0x17FF_FFEE, // b    rec
        0xD65F_03C0, // ret
    ];

    #[test]
    fn walker_matches_clang() {
        assert_eq!(walker(), CLANG.to_vec());
    }

    fn seg(off: u32, b: &[u8]) -> (u32, Vec<u8>) {
        (off, b.to_vec())
    }

    #[test]
    fn no_segments_emit_nothing() {
        assert!(plan(&[], 65536).unwrap().is_none());
    }

    #[test]
    fn body_is_walker_then_length_then_records() {
        let segs = [seg(4, &[1, 2, 3]), seg(0, &[]), seg(5, &[9])];
        let f = plan(&segs, 65536).unwrap().unwrap();
        assert_eq!(f.symbols, [INIT_LABEL_SYMBOL, INIT_MEMORY_SYMBOL]);
        assert!(f.relocations.is_empty() && !f.is_object);
        let records = read_back_records(&f.code).unwrap();
        assert_eq!(
            records,
            &[
                4, 0, 0, 0, 3, 0, 0, 0, 1, 2, 3, 0, // seg 0, padded
                0, 0, 0, 0, 0, 0, 0, 0, // seg 1, empty
                5, 0, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0, // seg 2, padded
            ][..]
        );
        assert_eq!(f.code.len(), WALKER_WORDS * 4 + 4 + records.len());
        // Later-wins: byte 5 is segment 2's.
        assert_eq!(
            served_image_from_records(records).unwrap(),
            vec![0, 0, 0, 0, 1, 9, 3]
        );
    }

    #[test]
    fn segment_past_memory_is_refused_and_exact_fit_is_not() {
        assert!(plan(&[seg(65535, &[1])], 65536).unwrap().is_some());
        assert!(plan(&[seg(65536, &[])], 65536).unwrap().is_some());
        let e = plan(&[seg(65535, &[1, 2])], 65536).unwrap_err();
        assert!(e.contains("past memory 0's initial size"), "{e}");
        let e = plan(&[seg(65537, &[])], 65536).unwrap_err();
        assert!(e.contains("segment 0"), "{e}");
        // A wrapping u32 end must not slip through.
        let e = plan(&[seg(u32::MAX, &[1, 2])], 65536).unwrap_err();
        assert!(e.contains("past memory 0"), "{e}");
        // #1826: inside a 4 GiB memory, a segment reaching its last byte is
        // refused by name (the read-back cannot index byte 0xFFFFFFFF).
        let four_gib = 1u64 << 32;
        let e = plan(&[seg(0xFFFF_FFFC, &[1, 2, 3, 4])], four_gib).unwrap_err();
        assert!(e.contains("#1826") && e.contains("0xFFFFFFFF"), "{e}");
        assert!(!e.contains("compiler bug"), "{e}");
        let e = plan(&[seg(u32::MAX, &[1])], four_gib).unwrap_err();
        assert!(e.contains("#1826"), "{e}");
    }

    #[test]
    fn read_back_gate_catches_a_first_wins_blob() {
        // Red-first: records packed in REVERSE declaration order serve the
        // first-declared segment's byte on the overlap — the gate refuses.
        let segs = vec![
            DataSegment {
                linmem_off: 0,
                bytes: vec![1, 1, 1],
            },
            DataSegment {
                linmem_off: 1,
                bytes: vec![2],
            },
        ];
        let reversed: Vec<DataSegment> = segs.iter().rev().cloned().collect();
        let records = pack_segment_records(&reversed);
        let mut body: Vec<u8> = walker().iter().flat_map(|w| w.to_le_bytes()).collect();
        body.extend_from_slice(&(records.len() as u32).to_le_bytes());
        body.extend_from_slice(&records);
        let e = validate_body(&body, &segs, 65536).unwrap_err();
        assert!(e.contains("disagree with the runtime"), "{e}");
        // ...and the correctly ordered blob passes.
        let records = pack_segment_records(&segs);
        let mut body: Vec<u8> = walker().iter().flat_map(|w| w.to_le_bytes()).collect();
        body.extend_from_slice(&(records.len() as u32).to_le_bytes());
        body.extend_from_slice(&records);
        validate_body(&body, &segs, 65536).unwrap();
    }

    #[test]
    fn read_back_refuses_a_body_without_the_adr() {
        let f = plan(&[seg(0, &[7])], 65536).unwrap().unwrap();
        let mut bad = f.code.clone();
        bad[0..4].copy_from_slice(&enc::ret().to_le_bytes());
        assert!(read_back_records(&bad).is_none());
        let mut trailing = f.code.clone();
        trailing.push(0);
        assert!(read_back_records(&trailing).is_none());
        let e = validate_body(&bad, &[], 65536).unwrap_err();
        assert!(e.contains("well-formed record blob"), "{e}");
    }
}
