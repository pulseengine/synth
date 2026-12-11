//! `safe-accesses.json` ingestion — VCR-MEM-004 / #901.
//!
//! scry (the PROVER, scry#114 / FEAT-046) emits a **non-exhaustive** list of
//! wasm memory accesses its sound abstract interpretation proved in-bounds
//! against the memory's guaranteed MINIMUM size. synth consumes it to skip
//! emitting the `--safety-bounds software` guard at exactly those sites: the
//! elision is proof-carrying (scry proves the access, synth's Rocq suite
//! proves the lowering) and attested (`sigil` reads the sidecar this module
//! emits).
//!
//! ```json
//! { "schema": "scry/safe-accesses/v1", "scry_version": "3.2.4",
//!   "module_sha256": "<hex>", "memory_min_bytes": 65536,
//!   "proven_safe": [ { "func": 4, "pc": 41, "op": "i32.load", "width": 4 } ] }
//! ```
//!
//! # Why this file is nearly all refusal logic
//!
//! Eliding a bounds check on a stale or mis-keyed analysis is a **memory-safety
//! hole**, not a stale optimization. So every question this module can ask is
//! answered fail-closed, and "fail closed" always means the SAME thing: an
//! EMPTY [`synth_memory::ProvenSafeSites`]-shaped verdict set, which degrades
//! the module to the ordinary software bounds check. It never means an error
//! and never means partial trust.
//!
//! 1. **`module_sha256` mismatch ⇒ refuse.** Verified against the exact bytes
//!    handed to the decoder — i.e. AFTER `.wat` parsing, after loom, and after
//!    the #418 arena-bind rewrite. That is deliberate: those rewrites shift
//!    function and operator indices, so binding the hash to the post-rewrite
//!    bytes makes index skew and byte skew the SAME gate. A file produced for
//!    the pre-rewrite module simply fails the hash and elides nothing.
//! 2. **`memory_min_bytes` disagreement ⇒ refuse.** The verdicts are proven
//!    against scry's declared floor; if synth's declared minimum for this
//!    module differs, every verdict is unsound HERE. A matching hash implies
//!    the two agree, so a mismatch means the producer is broken — and trusting
//!    a broken prover is the hole this module exists to close.
//! 3. **Wrong/absent schema, malformed JSON, unreadable file ⇒ refuse** with a
//!    diagnostic and exit 0. This is the `wsc.facts` fail-safe skew rule
//!    ([`crate::wsc_facts`], loom#231 Q4) applied to a JSON carrier: the
//!    verdicts are an optional accelerator, so no input may turn a successful
//!    compile into a failed one.
//! 4. **The key is self-checking.** `(func, pc)` is the RAW wasmparser
//!    operator index space: `pc` is the 0-based position of the operator
//!    among EVERY operator the function body's `OperatorsReader` yields —
//!    `nop` and the final `end` included — the space scry's own guard
//!    refinement walks (`ops[pc..pc+4]`, scry#114 §2). That is NOT the index
//!    into synth's decoded `FunctionOps::ops`: the decoder drops `nop`, so
//!    after the first `nop` every decoded index is one smaller per `nop`
//!    passed. [`ProvenSafeIngest::validate_function`] TRANSLATES each `pc`
//!    through the decoder's parallel `FunctionOps::op_raw_index` table to the
//!    decoded index, then checks the entry against the DECODED stream: `pc`
//!    must name a decoded op (a `pc` naming a `nop`, or past the body, does
//!    not), that op must be a memory access, and its access width must equal
//!    the declared `width`. An entry that fails is DROPPED with a counted
//!    diagnostic. The marks it returns are DECODED indices — the space the ARM
//!    backend's guard elision (and #494's marks) consume. So if a producer ever
//!    emits byte offsets instead of operator indices, essentially every entry
//!    fails and the build elides NOTHING loudly — instead of stripping the
//!    guard off the wrong access silently. (Before the translation existed,
//!    `ops[pc]` was indexed directly, so a raw `pc` after a `nop` validated the
//!    NEXT decoded operator; a same-width access there had ITS guard stripped
//!    while the proven access kept its own — a check the width test cannot
//!    catch.)
//!
//! Absence from `proven_safe` means **"not proven"**, never "unsafe": an
//! unlisted site keeps its guard.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};

use crate::wasm_decoder::{RawOpIndex, decoded_index_of_raw};
use crate::wasm_op::WasmOp;

/// The producer schema this consumer understands (scry#114).
pub const SAFE_ACCESSES_SCHEMA: &str = "scry/safe-accesses/v1";

/// The attestation schema synth emits for sigil.
pub const ELISION_ATTESTATION_SCHEMA: &str = "synth-proven-safe-elisions-v1";

// =============================================================================
// The producer document
// =============================================================================

/// One access site scry claims to have proven in-bounds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SafeSite {
    /// Full wasm function index (imported functions first, then local ones) —
    /// the same space as `FunctionOps::index`.
    pub func: u32,
    /// 0-based RAW operator index within the function body: the position
    /// among every operator wasmparser yields, `nop` and the final `end`
    /// included (NOT the index into synth's `nop`-free decoded stream).
    pub pc: u32,
    /// The operator mnemonic scry saw (e.g. `"i32.load"`). Diagnostic only —
    /// the WIDTH is what gets machine-checked, since it is the field whose
    /// disagreement would change which bytes are covered.
    #[serde(default)]
    pub op: String,
    /// Access width in bytes. Checked against the decoded op.
    pub width: u32,
}

/// The raw `safe-accesses.json` shape. Unknown fields are IGNORED
/// (forward-compatible with a newer scry adding `premises`/`counts`
/// alongside), but the fields synth's soundness rests on are all required —
/// a missing one is a parse failure, hence a refusal.
#[derive(Debug, Clone, Deserialize)]
struct RawDocument {
    schema: String,
    #[serde(default)]
    scry_version: String,
    module_sha256: String,
    memory_min_bytes: u64,
    #[serde(default)]
    proven_safe: Vec<SafeSite>,
}

// =============================================================================
// Ingestion
// =============================================================================

/// The result of ingesting a `safe-accesses.json`. TOTAL by design — there is
/// deliberately no `Result` in [`ingest`]'s return type, mirroring
/// [`crate::wsc_facts::parse_wsc_facts`]: no input may turn a successful
/// compile into a failed one.
///
/// When [`ProvenSafeIngest::accepted`] is false, [`ProvenSafeIngest::offered`]
/// is EMPTY — a refused document is not trusted piecemeal — and
/// [`ProvenSafeIngest::refusal`] names why.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProvenSafeIngest {
    /// Did the document clear every whole-file gate (schema, hash, memory
    /// floor)? False ⇒ elide nothing.
    pub accepted: bool,
    /// `Some(reason)` exactly when `accepted` is false.
    pub refusal: Option<String>,
    /// The producer version string, for the attestation. Empty if absent or
    /// the document was unreadable.
    pub scry_version: String,
    /// The `module_sha256` the document declared (hex, as written). Empty when
    /// the document did not parse.
    pub declared_module_sha256: String,
    /// The sha256 synth computed over the module it is actually compiling.
    pub actual_module_sha256: String,
    /// The `memory_min_bytes` the document declared.
    pub declared_memory_min_bytes: u64,
    /// Sites the document offered, once the whole-file gates passed. These are
    /// candidates: each still faces [`ProvenSafeIngest::validate_function`].
    pub offered: Vec<SafeSite>,
    /// Human-facing diagnostics (warnings). Never an error.
    pub diagnostics: Vec<String>,
}

impl ProvenSafeIngest {
    /// A refusal the CALLER establishes, for a gate that cannot be checked
    /// inside this module. #932: the memory floor is derived by the CLI from
    /// the decoded module, so "no floor could be established" is refusable only
    /// out there — and it must refuse, not fall back to a `0` floor, because
    /// every verdict validated against a zero-byte floor is vacuous.
    pub fn refused(reason: impl Into<String>) -> Self {
        Self::refuse(reason)
    }

    /// A refusal: nothing trusted, one named reason.
    fn refuse(reason: impl Into<String>) -> Self {
        let reason = reason.into();
        Self {
            accepted: false,
            diagnostics: vec![reason.clone()],
            refusal: Some(reason),
            ..Self::default()
        }
    }

    /// Sites this document offered for one function, in `pc` order.
    pub fn offered_for_func(&self, func: u32) -> Vec<&SafeSite> {
        let mut v: Vec<&SafeSite> = self.offered.iter().filter(|s| s.func == func).collect();
        v.sort_by_key(|s| s.pc);
        v
    }

    /// **The self-checking key.** Validate this function's offered sites
    /// against the operator stream synth actually decoded, and return the
    /// DECODED operator indices that survive — the per-site elision marks.
    ///
    /// `ops` is the decoded stream and `op_raw_index` its parallel
    /// raw-operator-index table (`FunctionOps::op_raw_index`). Each site's
    /// `pc` is a RAW index (module doc, property 4); it is translated to the
    /// decoded index `i` with `op_raw_index[i] == pc` before any check. The
    /// returned marks are decoded indices (what the backend consumes); the raw
    /// `pc` of mark `m` is `op_raw_index[m]`.
    ///
    /// An entry is DROPPED (with a diagnostic pushed into `notes`) when:
    /// - `pc` names no decoded operator — past the end of the body, or an
    ///   operator the decoder drops (`nop`);
    /// - the op at `pc` is not a linear-memory access;
    /// - the op's access width differs from the declared `width`.
    ///
    /// If `op_raw_index` is not parallel to `ops` (a hand-built
    /// `FunctionOps`), no translation is possible and EVERY site is dropped:
    /// fail closed, never "assume raw == decoded".
    ///
    /// Dropping rather than refusing the whole file is deliberate and matches
    /// the `wsc.facts` per-record rule: a newer scry proving an access class
    /// synth does not guard must not invalidate the sites it does guard. The
    /// safety direction is preserved either way — a dropped entry keeps its
    /// guard.
    pub fn validate_function(
        &self,
        func: u32,
        ops: &[WasmOp],
        op_raw_index: &[u32],
        notes: &mut Vec<String>,
    ) -> Vec<usize> {
        let mut marks = Vec::new();
        for site in self.offered_for_func(func) {
            let idx = match decoded_index_of_raw(ops.len(), op_raw_index, site.pc) {
                RawOpIndex::Decoded(i) => i,
                RawOpIndex::NoTable => {
                    notes.push(format!(
                        "func {func} pc {} — no raw-operator-index table for this function \
                         ({} entries for {} decoded operators), so the raw pc cannot be \
                         translated; entry DROPPED, guard retained",
                        site.pc,
                        op_raw_index.len(),
                        ops.len()
                    ));
                    continue;
                }
                RawOpIndex::PastEnd { raw_len } => {
                    notes.push(format!(
                        "func {func} pc {} — out of range (function has {raw_len} operators); \
                         entry DROPPED, guard retained. If the producer emitted wasm BYTE \
                         OFFSETS, the key space is wrong: `pc` is the 0-based OPERATOR index",
                        site.pc
                    ));
                    continue;
                }
                RawOpIndex::DroppedByDecoder => {
                    notes.push(format!(
                        "func {func} pc {} — names an operator the decoder drops (nop), \
                         not a linear-memory access; entry DROPPED, guard retained \
                         (claimed op '{}')",
                        site.pc, site.op
                    ));
                    continue;
                }
            };
            let op = &ops[idx];
            let Some(actual_width) = access_width(op) else {
                notes.push(format!(
                    "func {func} pc {} — the operator there is {op:?}, not a linear-memory \
                     access; entry DROPPED, guard retained (claimed op '{}')",
                    site.pc, site.op
                ));
                continue;
            };
            if actual_width != site.width {
                notes.push(format!(
                    "func {func} pc {} — declared width {} B disagrees with the decoded \
                     operator {op:?} ({actual_width} B); entry DROPPED, guard retained",
                    site.pc, site.width
                ));
                continue;
            }
            marks.push(idx);
        }
        marks.sort_unstable();
        marks.dedup();
        marks
    }
}

/// Access width in bytes of a linear-memory operator, or `None` when the
/// operator is not a linear-memory access.
///
/// This is the width the BOUNDS CHECK covers (the number of bytes touched),
/// not the value width: `i32.load8_u` touches 1 byte, `i64.load32_u` touches 4.
pub fn access_width(op: &WasmOp) -> Option<u32> {
    Some(match op {
        WasmOp::I32Load8S { .. }
        | WasmOp::I32Load8U { .. }
        | WasmOp::I32Store8 { .. }
        | WasmOp::I64Load8S { .. }
        | WasmOp::I64Load8U { .. }
        | WasmOp::I64Store8 { .. } => 1,
        WasmOp::I32Load16S { .. }
        | WasmOp::I32Load16U { .. }
        | WasmOp::I32Store16 { .. }
        | WasmOp::I64Load16S { .. }
        | WasmOp::I64Load16U { .. }
        | WasmOp::I64Store16 { .. } => 2,
        WasmOp::I32Load { .. }
        | WasmOp::I32Store { .. }
        | WasmOp::I64Load32S { .. }
        | WasmOp::I64Load32U { .. }
        | WasmOp::I64Store32 { .. }
        | WasmOp::F32Load { .. }
        | WasmOp::F32Store { .. } => 4,
        WasmOp::I64Load { .. }
        | WasmOp::I64Store { .. }
        | WasmOp::F64Load { .. }
        | WasmOp::F64Store { .. } => 8,
        WasmOp::V128Load { .. } | WasmOp::V128Store { .. } => 16,
        _ => return None,
    })
}

/// **The strip scope**, as the access's memarg offset: the i32 load/store
/// family on memory 0. These are the accesses whose `--safety-bounds
/// software` guard a mark removes on every consuming backend (the ARM direct
/// selector's `apply_mem_bounds_elision` call sites, the RV32 selector's
/// `emit_bounds_check`, the AArch64 selector's `form_ea`).
///
/// [`access_width`] is wider on purpose: it validates the KEY, and a document
/// may list an i64, float or v128 access. No backend strips those guards, so
/// [`strippable_marks`] drops such a mark instead of letting the attestation
/// record an elision that did not happen. A memory-k access
/// (`WasmOp::MultiMemory`) and the bulk operations are not accesses to
/// [`access_width`] at all and never reach this point.
pub fn strip_scope_offset(op: &WasmOp) -> Option<u32> {
    match op {
        WasmOp::I32Load { offset, .. }
        | WasmOp::I32Load8S { offset, .. }
        | WasmOp::I32Load8U { offset, .. }
        | WasmOp::I32Load16S { offset, .. }
        | WasmOp::I32Load16U { offset, .. }
        | WasmOp::I32Store { offset, .. }
        | WasmOp::I32Store8 { offset, .. }
        | WasmOp::I32Store16 { offset, .. } => Some(*offset),
        _ => None,
    }
}

/// Narrow the key-validated `marks` of one function
/// ([`ProvenSafeIngest::validate_function`]) to the ones a backend strips, so
/// that the attestation lists exactly the guards that were removed. A mark is
/// DROPPED (with a diagnostic pushed into `notes`, guard retained) when:
/// - the operator is outside the strip scope ([`strip_scope_offset`]);
/// - `offset + width` exceeds `memory_min_bytes`: no address makes that
///   access in-bounds against the floor the document was proven for, so the
///   verdict contradicts synth's own arithmetic. The guard there is an
///   unconditional trap, and it stays.
pub fn strippable_marks(
    func: u32,
    ops: &[WasmOp],
    marks: Vec<usize>,
    memory_min_bytes: u32,
    notes: &mut Vec<String>,
) -> Vec<usize> {
    marks
        .into_iter()
        .filter(|&pc| {
            let Some(op) = ops.get(pc) else {
                return false;
            };
            let Some(offset) = strip_scope_offset(op) else {
                notes.push(format!(
                    "func {func} pc {pc} — {op:?} is outside the strip scope (the i32 \
                     load/store family on memory 0); entry DROPPED, guard retained"
                ));
                return false;
            };
            let width = access_width(op).unwrap_or(u32::MAX);
            if u64::from(offset) + u64::from(width) > u64::from(memory_min_bytes) {
                notes.push(format!(
                    "func {func} pc {pc} — {op:?} cannot be in bounds: offset + width \
                     exceeds the {memory_min_bytes} B floor; entry DROPPED, guard retained"
                ));
                return false;
            }
            true
        })
        .collect()
}

/// The marks a backend may consume for the stream it is about to SELECT.
/// `marks` index `driver_ops`, the stream the driver validated them against;
/// a backend that rewrites that stream before selection passes the rewritten
/// one as `selected_ops` (the `memory.grow(0)` fold on RV32, as on ARM), a
/// backend that does not passes the same slice twice.
///
/// ALL OR NOTHING, loudly: if the two streams differ in length, or any mark
/// does not name a strip-scope access of the selected stream, every mark is
/// dropped and every guard is emitted. A shifted index would strip the guard
/// off an access nobody proved.
pub fn marks_for_selection(
    driver_ops: &[WasmOp],
    selected_ops: &[WasmOp],
    marks: &[usize],
    backend: &str,
) -> Vec<usize> {
    if marks.is_empty() {
        return Vec::new();
    }
    let why = if selected_ops.len() != driver_ops.len() {
        "a pre-selection rewrite (the memory.grow(0) fold) shifted op indices"
    } else if marks
        .iter()
        .any(|&pc| selected_ops.get(pc).and_then(strip_scope_offset).is_none())
    {
        "a mark does not name an i32 load/store of the stream being selected"
    } else {
        return marks.to_vec();
    };
    eprintln!(
        "proven-safe: DECLINE {} bounds-guard elision mark(s) dropped on the {backend} \
         backend — {why}, so the (func, pc) keys no longer name the accesses scry proved \
         (VCR-MEM-004 defensive gate, #901); every guard is retained",
        marks.len()
    );
    Vec::new()
}

/// Ingest a `safe-accesses.json`, binding it to `module_bytes` (the EXACT
/// bytes synth is compiling) and to `memory_min_bytes` (synth's own declared
/// linear-memory minimum). Total: every input yields a verdict, never an error.
///
/// `module_bytes` must be the post-`.wat`-parse, post-loom, post-arena-bind
/// buffer handed to the decoder — see the module docs for why that choice
/// makes index skew and byte skew one gate.
pub fn ingest(path: &Path, module_bytes: &[u8], memory_min_bytes: u32) -> ProvenSafeIngest {
    let actual = hex_sha256(module_bytes);

    let text = match std::fs::read_to_string(path) {
        Ok(t) => t,
        Err(e) => {
            return ProvenSafeIngest {
                actual_module_sha256: actual,
                ..ProvenSafeIngest::refuse(format!(
                    "--proven-safe {}: cannot read the file ({e}); NO bounds guard is \
                     elided (fail closed) and the compile continues unchanged",
                    path.display()
                ))
            };
        }
    };

    let doc: RawDocument = match serde_json::from_str(&text) {
        Ok(d) => d,
        Err(e) => {
            return ProvenSafeIngest {
                actual_module_sha256: actual,
                ..ProvenSafeIngest::refuse(format!(
                    "--proven-safe {}: not a well-formed `{SAFE_ACCESSES_SCHEMA}` document \
                     ({e}); NO bounds guard is elided (fail closed) and the compile \
                     continues unchanged",
                    path.display()
                ))
            };
        }
    };

    if doc.schema != SAFE_ACCESSES_SCHEMA {
        return ProvenSafeIngest {
            actual_module_sha256: actual,
            scry_version: doc.scry_version.clone(),
            declared_module_sha256: doc.module_sha256.clone(),
            declared_memory_min_bytes: doc.memory_min_bytes,
            ..ProvenSafeIngest::refuse(format!(
                "--proven-safe {}: schema is '{}', expected '{SAFE_ACCESSES_SCHEMA}'; \
                 NO bounds guard is elided (fail closed)",
                path.display(),
                doc.schema
            ))
        };
    }

    // ---- GATE 1: the verdicts must be bound to THIS module. ----
    // A stale analysis is a memory-safety hole, not a stale optimization.
    if !doc.module_sha256.eq_ignore_ascii_case(&actual) {
        return ProvenSafeIngest {
            actual_module_sha256: actual.clone(),
            scry_version: doc.scry_version.clone(),
            declared_module_sha256: doc.module_sha256.clone(),
            declared_memory_min_bytes: doc.memory_min_bytes,
            ..ProvenSafeIngest::refuse(format!(
                "--proven-safe {}: REFUSED — module_sha256 mismatch. The file was produced \
                 for {}, but this compile's module hashes to {actual}. Eliding a bounds \
                 check on a stale analysis is a memory-safety hole, not a stale \
                 optimization, so NO guard is elided. (The hash covers the bytes handed to \
                 the decoder — after .wat parsing, after loom, and after the #418 \
                 arena-bind rewrite — so a module rewrite that shifts operator indices \
                 lands here too.)",
                path.display(),
                if doc.module_sha256.is_empty() {
                    "<empty>"
                } else {
                    &doc.module_sha256
                }
            ))
        };
    }

    // ---- GATE 2: the verdicts must be proven against THIS memory floor. ----
    // A matching hash implies these agree; a mismatch means the producer is
    // broken, and a broken prover must not be trusted.
    if doc.memory_min_bytes != u64::from(memory_min_bytes) {
        return ProvenSafeIngest {
            actual_module_sha256: actual,
            scry_version: doc.scry_version.clone(),
            declared_module_sha256: doc.module_sha256.clone(),
            declared_memory_min_bytes: doc.memory_min_bytes,
            ..ProvenSafeIngest::refuse(format!(
                "--proven-safe {}: REFUSED — memory_min_bytes disagreement. The verdicts \
                 were proven against a {} B floor; synth's declared linear-memory minimum \
                 for this module is {memory_min_bytes} B. The module_sha256 MATCHED, so \
                 these should be equal — a disagreement means the producer is broken, and \
                 verdicts from a broken prover are not trusted. NO guard is elided.",
                path.display(),
                doc.memory_min_bytes
            ))
        };
    }

    let mut diagnostics = Vec::new();
    if doc.proven_safe.is_empty() {
        diagnostics.push(format!(
            "--proven-safe {}: accepted, but the document proves ZERO access sites — \
             nothing to elide (every guard is retained)",
            path.display()
        ));
    }

    ProvenSafeIngest {
        accepted: true,
        refusal: None,
        scry_version: doc.scry_version,
        declared_module_sha256: doc.module_sha256,
        actual_module_sha256: actual,
        declared_memory_min_bytes: doc.memory_min_bytes,
        offered: doc.proven_safe,
        diagnostics,
    }
}

/// Lowercase hex sha256 — the `module_sha256` convention.
pub fn hex_sha256(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in digest {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

// =============================================================================
// Attestation (loop step 6 — what sigil reads)
// =============================================================================

/// One elided site, as attested.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AttestedElision {
    pub func: u32,
    /// Operator index within the function body.
    pub pc: u32,
    pub op: String,
    pub width: u32,
    /// Who authorized this elision. `"scry/safe-accesses/v1"` today; the
    /// field exists so a future site elided on a DIFFERENT authority (e.g.
    /// #494's per-site ordeal certificate) is distinguishable in one file.
    pub authority: String,
}

/// The `synth-proven-safe-elisions-v1` sidecar.
///
/// **Emitted on refusal too**, carrying `accepted: false` plus the reason and
/// the offered-but-not-elided count. A sidecar that only appears on success is
/// a brag sheet, not an attestation: sigil must be able to tell "nothing to
/// elide" from "file rejected".
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ElisionAttestation {
    pub schema: String,
    /// `CARGO_PKG_VERSION` of the synth that produced the ELF.
    pub synth_version: String,
    /// The producer's version string, as declared.
    pub scry_version: String,
    /// The sha256 synth computed over the module it compiled. This is the
    /// authoritative binding — `declared_module_sha256` is what the file said.
    pub module_sha256: String,
    pub declared_module_sha256: String,
    /// Synth's declared linear-memory minimum, in bytes. RQ-57-SENTINEL:
    /// `None` = NO floor could be established (e.g. the module's memory is
    /// imported, #932) — serialized as an explicit `null`, never as a `0` that
    /// collides with a real (and self-refuting) zero-byte floor. The #932 fix
    /// commented the CLI's `unwrap_or(0)` "unreachable by construction"; the
    /// RQ-57 sweep proved that FALSE — refusal attestations reach it — so the
    /// absence is now typed instead of argued.
    pub memory_min_bytes: Option<u32>,
    pub declared_memory_min_bytes: u64,
    /// The `--safety-bounds` mode in force. Elisions only change emitted bytes
    /// under `software`; any other mode is recorded so an auditor sees why the
    /// elision count is zero.
    pub safety_bounds: String,
    /// Did the document clear the whole-file gates?
    pub accepted: bool,
    /// Why not, when `accepted` is false.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub refusal: Option<String>,
    /// How many sites the document offered.
    pub sites_offered: usize,
    /// How many survived key validation AND were actually stripped.
    pub sites_elided: usize,
    /// Offered sites that were dropped — bad key, wrong width, a specialized
    /// function, or a non-`software` bounds mode. `offered - elided`.
    pub sites_not_elided: usize,
    /// The elision set proper.
    pub elisions: Vec<AttestedElision>,
    /// Every warning the ingestion and validation emitted, verbatim.
    pub diagnostics: Vec<String>,
}

impl ElisionAttestation {
    /// Serialize to pretty JSON.
    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).expect("ElisionAttestation serializes")
    }

    /// `foo.elf` → `foo.proven-safe-elisions.json`, mirroring
    /// [`crate::SafetyManifest::sidecar_path`]'s shape.
    pub fn sidecar_path(elf_path: &Path) -> PathBuf {
        let mut p = elf_path.to_path_buf();
        let stem = elf_path
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_else(|| "out".to_string());
        p.set_file_name(format!("{stem}.proven-safe-elisions.json"));
        p
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use std::sync::atomic::{AtomicU32, Ordering};

    /// A fixture directory unique to THIS PROCESS and THIS CALL, removed on drop.
    ///
    /// #1309: these fixtures used to live at a FIXED
    /// `temp_dir()/proven_safe_901_unit`, so every process that ran these tests
    /// wrote the same file names — two `cargo test` invocations on one machine,
    /// or two jobs on one self-hosted runner, of which this project has several.
    /// `File::create` truncates, so one process could read a fixture another was
    /// half-way through rewriting, and `ingest` would refuse a document that is
    /// valid on disk a millisecond later.
    ///
    /// That was filed from reading, not from an observed failure. It has since
    /// been observed: 8 concurrent processes x 6 rounds = 48 runs of these
    /// tests against the pre-fix code failed 16 times (33 %), in
    /// `valid_sites_become_marks_901`, `width_disagreement_is_dropped_901` and
    /// `sites_are_keyed_per_function_901`. The repro is
    /// `scripts/repro/proven_safe_fixture_race_1309.py`.
    ///
    /// The shape follows the one already used for compile outputs
    /// (`artifact_guard::unique_artifact`, #977): process id plus a counter, so
    /// no two runs and no two calls can collide. The `Drop` is what #1309's
    /// done-when additionally asks for — a unique directory that cleans up.
    struct Fixtures(PathBuf);

    impl Fixtures {
        fn new() -> Self {
            static SEQ: AtomicU32 = AtomicU32::new(0);
            let n = SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir()
                .join(format!("proven_safe_901_unit-{}-{n}", std::process::id()));
            // A pid is reused eventually, so do not trust an existing directory.
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("mk tempdir");
            Self(dir)
        }

        fn write(&self, name: &str, body: &str) -> PathBuf {
            let p = self.0.join(name);
            let mut f = std::fs::File::create(&p).expect("create");
            f.write_all(body.as_bytes()).expect("write");
            p
        }

        /// A path inside this run's directory that is deliberately NOT created.
        fn absent(&self, name: &str) -> PathBuf {
            self.0.join(name)
        }
    }

    impl Drop for Fixtures {
        fn drop(&mut self) {
            // Best-effort: a test that already failed must not be reported as a
            // cleanup failure instead.
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    const MODULE: &[u8] = b"\0asm\x01\0\0\0 pretend this is a module";

    fn doc(hash: &str, min: u64, sites: &str) -> String {
        format!(
            r#"{{ "schema": "scry/safe-accesses/v1", "scry_version": "3.2.4",
                  "module_sha256": "{hash}", "memory_min_bytes": {min},
                  "premises": {{ "bounded_memory": true }},
                  "counts": {{ "access_sites": 9, "proven_safe": 1 }},
                  "proven_safe": [{sites}] }}"#
        )
    }

    // ---- PROPERTY 1: fail closed on module_sha256 mismatch ------------------

    #[test]
    fn hash_mismatch_refuses_everything_901() {
        let stale = "0".repeat(64);
        let fx = Fixtures::new();
        let p = fx.write(
            "stale.json",
            &doc(
                &stale,
                65536,
                r#"{"func":0,"pc":1,"op":"i32.load","width":4}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        assert!(!r.accepted, "a stale analysis must never be accepted");
        assert!(
            r.offered.is_empty(),
            "a refused document is not trusted piecemeal"
        );
        let why = r.refusal.expect("a refusal names its reason");
        assert!(why.contains("module_sha256 mismatch"), "{why}");
        // Both values are named so the operator can tell WHICH module it was for.
        assert!(why.contains(&stale), "{why}");
        assert!(why.contains(&hex_sha256(MODULE)), "{why}");
    }

    #[test]
    fn matching_hash_is_accepted_and_case_insensitive_901() {
        let h = hex_sha256(MODULE).to_uppercase();
        let fx = Fixtures::new();
        let p = fx.write(
            "good.json",
            &doc(&h, 65536, r#"{"func":0,"pc":1,"op":"i32.load","width":4}"#),
        );
        let r = ingest(&p, MODULE, 65536);
        assert!(r.accepted, "{:?}", r.refusal);
        assert_eq!(r.offered.len(), 1);
        assert_eq!(r.scry_version, "3.2.4");
    }

    /// Any change to the module — a single flipped byte, which is what a
    /// pre-compile rewrite looks like — refuses.
    #[test]
    fn one_flipped_module_byte_refuses_901() {
        let fx = Fixtures::new();
        let p = fx.write(
            "flip.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":1,"op":"i32.load","width":4}"#,
            ),
        );
        let mut rewritten = MODULE.to_vec();
        rewritten.push(0x00);
        let r = ingest(&p, &rewritten, 65536);
        assert!(!r.accepted);
        assert!(r.refusal.unwrap().contains("module_sha256 mismatch"));
    }

    // ---- PROPERTY: fail closed on the memory floor --------------------------

    #[test]
    fn memory_min_bytes_disagreement_refuses_901() {
        let fx = Fixtures::new();
        let p = fx.write(
            "floor.json",
            &doc(
                &hex_sha256(MODULE),
                131072,
                r#"{"func":0,"pc":1,"op":"i32.load","width":4}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        assert!(!r.accepted);
        let why = r.refusal.unwrap();
        assert!(why.contains("memory_min_bytes disagreement"), "{why}");
        assert!(why.contains("131072") && why.contains("65536"), "{why}");
    }

    // ---- PROPERTY: malformed ⇒ no elisions, a diagnostic, never an error ----

    #[test]
    fn malformed_missing_and_wrong_schema_all_refuse_without_erroring_901() {
        let h = hex_sha256(MODULE);
        let cases = vec![
            ("missing", None),
            ("garbage.json", Some("this is not json {{{".to_string())),
            ("empty.json", Some(String::new())),
            (
                "wrongschema.json",
                Some(doc(&h, 65536, "").replace(SAFE_ACCESSES_SCHEMA, "scry/safe-accesses/v2")),
            ),
            (
                "nohash.json",
                Some(r#"{"schema":"scry/safe-accesses/v1","memory_min_bytes":65536}"#.to_string()),
            ),
            (
                "sitegarbage.json",
                Some(doc(&h, 65536, r#"{"func":"four","pc":1,"width":4}"#)),
            ),
        ];
        let fx = Fixtures::new();
        for (name, body) in cases {
            let p = match body {
                Some(b) => fx.write(name, &b),
                // Inside THIS run's directory, so "missing" means missing for
                // this process — not "missing unless another process made it".
                None => fx.absent("definitely-absent.json"),
            };
            let r = ingest(&p, MODULE, 65536);
            assert!(!r.accepted, "'{name}' must not be accepted");
            assert!(r.offered.is_empty(), "'{name}' offered sites");
            assert!(r.refusal.is_some(), "'{name}' refused without a reason");
            assert!(!r.diagnostics.is_empty(), "'{name}' refused silently");
        }
    }

    #[test]
    fn unknown_fields_are_tolerated_901() {
        // A newer scry adding fields must not break an older synth.
        let fx = Fixtures::new();
        let p = fx.write(
            "future.json",
            &format!(
                r#"{{ "schema": "scry/safe-accesses/v1", "scry_version": "9.9.9",
                      "module_sha256": "{}", "memory_min_bytes": 65536,
                      "brand_new_field": {{ "nested": [1,2,3] }},
                      "proven_safe": [{{"func":0,"pc":1,"op":"i32.load","width":4,
                                        "confidence":"high"}}] }}"#,
                hex_sha256(MODULE)
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        assert!(r.accepted, "{:?}", r.refusal);
        assert_eq!(r.offered.len(), 1);
    }

    #[test]
    fn accepted_but_empty_is_diagnosed_901() {
        let fx = Fixtures::new();
        let p = fx.write("none.json", &doc(&hex_sha256(MODULE), 65536, ""));
        let r = ingest(&p, MODULE, 65536);
        assert!(r.accepted);
        assert!(r.offered.is_empty());
        assert!(
            r.diagnostics
                .iter()
                .any(|d| d.contains("ZERO access sites")),
            "an accepted-but-vacuous document must say so: {:?}",
            r.diagnostics
        );
    }

    // ---- PROPERTY 4: the key is self-checking -------------------------------

    fn ops() -> Vec<WasmOp> {
        vec![
            WasmOp::LocalGet(0), // 0
            WasmOp::I32Load {
                offset: 0,
                align: 2,
            }, // 1  — 4 B
            WasmOp::LocalGet(0), // 2
            WasmOp::I32Load8U {
                offset: 1,
                align: 0,
            }, // 3  — 1 B
            WasmOp::I32Add,      // 4
            WasmOp::I64Store {
                offset: 8,
                align: 3,
            }, // 5  — 8 B
        ]
    }

    /// The raw-operator-index table of a `nop`-free body: identity.
    fn raw() -> Vec<u32> {
        (0..ops().len() as u32).collect()
    }

    #[test]
    fn valid_sites_become_marks_901() {
        let fx = Fixtures::new();
        let p = fx.write(
            "marks.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":5,"op":"i64.store","width":8},
                   {"func":0,"pc":1,"op":"i32.load","width":4},
                   {"func":0,"pc":3,"op":"i32.load8_u","width":1}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        let mut notes = Vec::new();
        assert_eq!(
            r.validate_function(0, &ops(), &raw(), &mut notes),
            vec![1, 3, 5]
        );
        assert!(notes.is_empty(), "{notes:?}");
    }

    /// A key-valid mark outside the strip scope (here the i64 store), or on
    /// an access no address makes in-bounds, is not handed to a backend: the
    /// guard stays, so the attestation must not list it.
    #[test]
    fn strippable_marks_keep_only_what_a_backend_strips_901() {
        let mut notes = Vec::new();
        assert_eq!(
            strippable_marks(0, &ops(), vec![1, 3, 5], 65536, &mut notes),
            vec![1, 3]
        );
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert!(notes[0].contains("pc 5") && notes[0].contains("outside the strip scope"));

        // A 2-byte floor: `i32.load` (4 B at offset 0) and `i32.load8_u
        // offset=1` (ends at byte 2) — only the second can be in bounds.
        let mut notes = Vec::new();
        assert_eq!(strippable_marks(0, &ops(), vec![1, 3], 2, &mut notes), [3]);
        assert!(notes[0].contains("pc 1") && notes[0].contains("cannot be in bounds"));
        let mut notes = Vec::new();
        assert!(strippable_marks(0, &ops(), vec![1, 3], 1, &mut notes).is_empty());
        assert_eq!(notes.len(), 2);
    }

    /// The backend-side gate drops EVERY mark when the stream it selects is
    /// not the one the marks were validated against.
    #[test]
    fn marks_for_selection_is_all_or_nothing_901() {
        let o = ops();
        assert_eq!(marks_for_selection(&o, &o, &[1, 3], "test"), [1, 3]);
        assert!(marks_for_selection(&o, &o, &[], "test").is_empty());
        // A shorter selected stream: an index shift.
        assert!(marks_for_selection(&o, &o[1..], &[1, 3], "test").is_empty());
        // Same length, but a mark on a non-access, on the i64 store, or out
        // of range.
        assert!(marks_for_selection(&o, &o, &[1, 2], "test").is_empty());
        assert!(marks_for_selection(&o, &o, &[1, 5], "test").is_empty());
        assert!(marks_for_selection(&o, &o, &[1, 6], "test").is_empty());
    }

    /// If the producer ever emits wasm BYTE OFFSETS instead of operator
    /// indices, the entries fall out of range or land on non-access operators —
    /// so the build elides nothing LOUDLY instead of stripping the wrong guard.
    #[test]
    fn byte_offsets_instead_of_op_indices_elide_nothing_loudly_901() {
        let fx = Fixtures::new();
        let p = fx.write(
            "byteoffsets.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":41,"op":"i32.load","width":4},
                   {"func":0,"pc":137,"op":"i32.load8_u","width":1}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        assert!(
            r.accepted,
            "the FILE is well formed — only the keys are wrong"
        );
        let mut notes = Vec::new();
        assert_eq!(
            r.validate_function(0, &ops(), &raw(), &mut notes),
            Vec::<usize>::new()
        );
        assert_eq!(notes.len(), 2);
        assert!(
            notes.iter().all(|n| n.contains("out of range")),
            "{notes:?}"
        );
        assert!(notes[0].contains("OPERATOR index"), "{notes:?}");
    }

    #[test]
    fn non_access_operator_is_dropped_901() {
        let fx = Fixtures::new();
        let p = fx.write(
            "nonaccess.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":4,"op":"i32.load","width":4}"#,
            ),
        );
        let mut notes = Vec::new();
        let marks = ingest(&p, MODULE, 65536).validate_function(0, &ops(), &raw(), &mut notes);
        assert_eq!(marks, Vec::<usize>::new());
        assert!(notes[0].contains("not a linear-memory access"), "{notes:?}");
    }

    #[test]
    fn width_disagreement_is_dropped_901() {
        // pc 3 is an i32.load8_u (1 B) but the file claims 4 B: the file and
        // the module disagree about which BYTES are covered — drop it.
        let fx = Fixtures::new();
        let p = fx.write(
            "width.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":3,"op":"i32.load","width":4},
                   {"func":0,"pc":1,"op":"i32.load","width":4}"#,
            ),
        );
        let mut notes = Vec::new();
        let marks = ingest(&p, MODULE, 65536).validate_function(0, &ops(), &raw(), &mut notes);
        assert_eq!(
            marks,
            vec![1],
            "the sound entry survives, the skewed one does not"
        );
        assert_eq!(notes.len(), 1);
        assert!(
            notes[0].contains("disagrees with the decoded operator"),
            "{notes:?}"
        );
    }

    #[test]
    fn sites_are_keyed_per_function_901() {
        let fx = Fixtures::new();
        let p = fx.write(
            "perfunc.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":7,"pc":1,"op":"i32.load","width":4}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        let mut notes = Vec::new();
        // Function 0 gets nothing: the verdict is func 7's.
        assert_eq!(
            r.validate_function(0, &ops(), &raw(), &mut notes),
            Vec::<usize>::new()
        );
        assert!(notes.is_empty());
        assert_eq!(r.validate_function(7, &ops(), &raw(), &mut notes), vec![1]);
    }

    // ---- the key is the RAW operator index: a `nop` must not skew it --------

    /// `nop; local.get 0; i32.load A; i32.load B` — decoded through the REAL
    /// decoder, which drops the `nop`. Raw pcs: nop=0, local.get=1, A=2, B=3.
    fn nop_load_chain() -> crate::wasm_decoder::FunctionOps {
        let wasm = wat::parse_str(
            r#"(module (memory 1)
                 (func (param i32) (result i32)
                   nop
                   local.get 0
                   i32.load offset=0
                   i32.load offset=4))"#,
        )
        .expect("wat");
        let mut fs = crate::wasm_decoder::decode_wasm_functions(&wasm).expect("decode");
        assert_eq!(fs.len(), 1);
        fs.remove(0)
    }

    /// THE defect: raw pc 2 names load A. Indexing the decoded stream directly
    /// validated `ops[2]` = load B (same width, so the width check passed) and
    /// marked B — stripping the guard off an access nobody proved.
    #[test]
    fn raw_pc_after_nop_marks_the_named_access_not_the_next_one() {
        let f = nop_load_chain();
        let fx = Fixtures::new();
        let p = fx.write(
            "nop.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":2,"op":"i32.load","width":4}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        let mut notes = Vec::new();
        // Decoded: local.get=0, A=1, B=2 — the mark must be A's DECODED index.
        assert_eq!(
            r.validate_function(0, &f.ops, &f.op_raw_index, &mut notes),
            vec![1],
            "raw pc 2 is load A (decoded index 1), not load B; notes: {notes:?}"
        );
        assert!(notes.is_empty(), "{notes:?}");
    }

    /// The decoder's raw table counts every operator wasmparser yields: the
    /// dropped `nop` (raw 0) and the final `end` (raw 4) included.
    #[test]
    fn decoder_raw_index_counts_nop_and_end() {
        let f = nop_load_chain();
        assert_eq!(f.ops.len(), 4, "{:?}", f.ops);
        assert_eq!(f.op_raw_index, vec![1, 2, 3, 4]);
        assert!(matches!(f.ops[3], WasmOp::End));
        assert_eq!(f.op_raw_index.len(), f.op_offsets.len());
    }

    /// Raw pc 3 names load B (decoded 2); raw pc 0 names the `nop` — no decoded
    /// operator, so it is DROPPED loudly and keeps every guard; raw pc 5 is
    /// past the body.
    #[test]
    fn raw_pc_naming_a_nop_or_past_the_body_is_dropped() {
        let f = nop_load_chain();
        let fx = Fixtures::new();
        let p = fx.write(
            "nop2.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":3,"op":"i32.load","width":4},
                   {"func":0,"pc":0,"op":"i32.load","width":4},
                   {"func":0,"pc":5,"op":"i32.load","width":4}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        let mut notes = Vec::new();
        assert_eq!(
            r.validate_function(0, &f.ops, &f.op_raw_index, &mut notes),
            vec![2]
        );
        assert_eq!(notes.len(), 2, "{notes:?}");
        assert!(
            notes[0].contains("pc 0") && notes[0].contains("decoder drops (nop)"),
            "{notes:?}"
        );
        assert!(
            notes[1].contains("pc 5") && notes[1].contains("out of range"),
            "{notes:?}"
        );
    }

    /// No raw table parallel to `ops` ⇒ nothing can be translated ⇒ every
    /// site dropped. Never "assume raw == decoded".
    #[test]
    fn missing_raw_index_table_fails_closed() {
        let fx = Fixtures::new();
        let p = fx.write(
            "noraw.json",
            &doc(
                &hex_sha256(MODULE),
                65536,
                r#"{"func":0,"pc":1,"op":"i32.load","width":4}"#,
            ),
        );
        let r = ingest(&p, MODULE, 65536);
        let mut notes = Vec::new();
        assert_eq!(
            r.validate_function(0, &ops(), &[], &mut notes),
            Vec::<usize>::new()
        );
        assert_eq!(notes.len(), 1);
        assert!(
            notes[0].contains("no raw-operator-index table"),
            "{notes:?}"
        );
    }

    // ---- access_width ------------------------------------------------------

    #[test]
    fn access_width_covers_the_bytes_touched_not_the_value_width_901() {
        assert_eq!(
            access_width(&WasmOp::I64Load32U {
                offset: 0,
                align: 2
            }),
            Some(4)
        );
        assert_eq!(
            access_width(&WasmOp::I64Store8 {
                offset: 0,
                align: 0
            }),
            Some(1)
        );
        assert_eq!(
            access_width(&WasmOp::I32Load16S {
                offset: 0,
                align: 1
            }),
            Some(2)
        );
        assert_eq!(
            access_width(&WasmOp::F64Load {
                offset: 0,
                align: 3
            }),
            Some(8)
        );
        assert_eq!(access_width(&WasmOp::I32Add), None);
        assert_eq!(access_width(&WasmOp::LocalGet(0)), None);
    }

    // ---- fixture isolation (#1309) ------------------------------------------

    /// The race probe (`scripts/repro/proven_safe_fixture_race_1309.py`) is the
    /// evidence that the OLD shape failed; this is the invariant that makes a
    /// regression fail immediately instead of one run in three. A future edit
    /// that reinstates a fixed path reds here, deterministically, in-process.
    #[test]
    fn fixture_dirs_are_unique_per_run_1309() {
        let a = Fixtures::new();
        let b = Fixtures::new();
        assert_ne!(
            a.0, b.0,
            "two runs must not share a fixture directory — that is #1309"
        );

        // Unique ACROSS processes, not merely within one: the pid is what makes
        // two concurrent `cargo test` invocations disjoint, and a counter alone
        // would not (both would start at 0).
        let pid = std::process::id().to_string();
        for d in [&a.0, &b.0] {
            let name = d.file_name().unwrap().to_string_lossy().to_string();
            assert!(
                name.contains(&pid),
                "fixture dir {name} does not carry the pid, so another process \
                 can collide with it"
            );
        }

        // Writing the same fixture NAME in both runs must touch different files.
        let pa = a.write("same-name.json", "a");
        let pb = b.write("same-name.json", "b");
        assert_ne!(pa, pb);
        assert_eq!(std::fs::read_to_string(&pa).unwrap(), "a");
        assert_eq!(std::fs::read_to_string(&pb).unwrap(), "b");
    }

    #[test]
    fn fixture_dir_is_removed_on_drop_1309() {
        let path = {
            let fx = Fixtures::new();
            fx.write("leftover.json", "{}");
            fx.0.clone()
        };
        assert!(
            !path.exists(),
            "the fixture directory must clean up after itself: {} survived",
            path.display()
        );
    }

    // ---- attestation -------------------------------------------------------

    #[test]
    fn attestation_sidecar_path_mirrors_the_safety_manifest_901() {
        assert_eq!(
            ElisionAttestation::sidecar_path(Path::new("/tmp/foo.elf")),
            PathBuf::from("/tmp/foo.proven-safe-elisions.json")
        );
        assert_eq!(
            ElisionAttestation::sidecar_path(Path::new("out")),
            PathBuf::from("out.proven-safe-elisions.json")
        );
    }

    #[test]
    fn refusal_is_attested_not_hidden_901() {
        let a = ElisionAttestation {
            schema: ELISION_ATTESTATION_SCHEMA.to_string(),
            synth_version: "0.55.0".to_string(),
            scry_version: "3.2.4".to_string(),
            module_sha256: "aa".repeat(32),
            declared_module_sha256: "bb".repeat(32),
            memory_min_bytes: Some(65536),
            declared_memory_min_bytes: 65536,
            safety_bounds: "software".to_string(),
            accepted: false,
            refusal: Some("module_sha256 mismatch".to_string()),
            sites_offered: 8,
            sites_elided: 0,
            sites_not_elided: 8,
            elisions: Vec::new(),
            diagnostics: vec!["refused".to_string()],
        };
        let json = a.to_json();
        // sigil must be able to tell "nothing to elide" from "file rejected".
        assert!(json.contains("\"accepted\": false"));
        assert!(json.contains("module_sha256 mismatch"));
        assert!(json.contains("\"sites_offered\": 8"));
        assert!(json.contains("\"sites_elided\": 0"));
        let back: ElisionAttestation = serde_json::from_str(&json).expect("round-trips");
        assert_eq!(back, a);
    }

    /// RQ-57-SENTINEL: an attestation with NO establishable floor (imported
    /// memory, #932) must serialize the absence as an explicit `null` — never
    /// as a `0` that reads as "synth declared a zero-byte floor". The #932 fix
    /// left the CLI's `unwrap_or(0)` behind a comment calling it unreachable;
    /// the sweep proved refusal attestations DO reach it, so v0.56.x shipped
    /// `"memory_min_bytes": 0` on exactly the #932 shape.
    #[test]
    fn no_floor_attests_null_not_zero_rq57() {
        let a = ElisionAttestation {
            schema: ELISION_ATTESTATION_SCHEMA.to_string(),
            synth_version: "0.56.1".to_string(),
            scry_version: "3.2.4".to_string(),
            module_sha256: "aa".repeat(32),
            declared_module_sha256: "aa".repeat(32),
            memory_min_bytes: None,
            declared_memory_min_bytes: 65536,
            safety_bounds: "software".to_string(),
            accepted: false,
            refusal: Some("no memory floor can be established".to_string()),
            sites_offered: 1,
            sites_elided: 0,
            sites_not_elided: 1,
            elisions: Vec::new(),
            diagnostics: Vec::new(),
        };
        let json = a.to_json();
        assert!(
            json.contains("\"memory_min_bytes\": null"),
            "absence must be an explicit null, got:\n{json}"
        );
        assert!(
            !json.contains("\"memory_min_bytes\": 0"),
            "the invented-0 floor must be unrepresentable, got:\n{json}"
        );
        let back: ElisionAttestation = serde_json::from_str(&json).expect("round-trips");
        assert_eq!(back, a);
    }
}
