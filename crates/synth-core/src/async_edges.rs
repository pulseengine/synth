//! P3-BUILTINS I4 (#1786): meld's `pulseengine:async-edges` custom section.
//!
//! meld describes each async-lower call between fused components, and (from
//! v3) each stream/future type a built-in names, in this section. A runtime
//! (kiln-async, kiln-builtins on a device) reads it to route the caller's
//! `[async-lower]` import to the edge's start adapter, re-enter the callee's
//! `[callback]`, and hand the result to the return adapter.
//!
//! synth defines NO format of its own here. The ARM relocatable writer copies
//! the section's bytes unchanged into an ALLOC read-only section and adds one
//! link-time pointer per edge export (docs/embedder-abi-relocatable-arm.md).
//! This module only READS the section, strictly, so that synth never ships
//! bytes it does not understand: every version, field and cross-reference it
//! cannot account for refuses the compile, naming the field.
//!
//! The layout is meld's (`meld-core/src/async_edges.rs`), frozen at three
//! versions. The field order of each version was read from meld's own writer
//! (`AsyncEdgePlan::section_bytes`) at the commit that last wrote it:
//!
//! | version | meld commit | difference |
//! |---|---|---|
//! | 1 | `05555b3a78` (#675) | no `flags`; `type_count` written as 0 |
//! | 2 | `c50f0147a4` (#742) | `flags` after `version`; `type_count` written as 0 |
//! | 3 | `fe5790ccec` (#747) | type entries after `type_count`; `adapter` always empty |
//!
//! ```text
//! version            uleb32   1, 2 or 3
//! flags              uleb32   v2+ only; bit 0 = single handle table, bits 1-31 reserved 0
//! max_edges          uleb32 = edge_count
//! max_subtasks       uleb32 > 0
//! max_waitable_sets  uleb32 > 0
//! max_events_per_set uleb32 > 0
//! edge_count         uleb32
//! edge[i]:
//!   caller           uleb32
//!   import_module    name
//!   import_field     name
//!   callee           uleb32
//!   start            name     export of the start adapter
//!   callback         name     export of the callee's [callback]
//!   return           name     export of the return adapter
//!   param_kind       u8       0 = flat, 1 = params pointer
//!   param_count      uleb32
//!   retptr           u8       0 = none, 1 = last param
//!   result_count     uleb32
//!   result_types     u8[result_count]   0x7f i32, 0x7e i64, 0x7d f32, 0x7c f64
//! type_count         uleb32   0 in v1 and v2
//! type[i]:                    v3 only
//!   kind             u8       0 = stream, 1 = future
//!   component        uleb32
//!   elem_size        uleb32   0 = untyped
//!   elem_align       uleb32   1 when elem_size = 0
//!   memory_present   u8       0 or 1
//!   memory           uleb32   only when memory_present = 1
//!   adapter          name     always empty in v3
//!   import_count     uleb32
//!   import[j]:       module name, field name
//! ```
//!
//! A name is a uleb32 byte length followed by UTF-8. Every uleb32 must be the
//! minimal encoding, which is what meld writes.

use std::collections::HashSet;

/// The custom section's name, as meld writes it.
pub const ASYNC_EDGES_SECTION_NAME: &str = "pulseengine:async-edges";

/// `flags` bit 0: single handle table (meld#666). Bits 1-31 are reserved.
pub const FLAG_SINGLE_HANDLE_TABLE: u32 = 1;

/// One async edge, as the section records it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncEdge {
    pub caller: u32,
    pub import_module: String,
    pub import_field: String,
    pub callee: u32,
    /// Export name of the start adapter.
    pub start: String,
    /// Export name of the callee's `[callback]`.
    pub callback: String,
    /// Export name of the return adapter.
    pub ret: String,
    pub param_kind: u8,
    pub param_count: u32,
    pub retptr: u8,
    pub result_types: Vec<u8>,
}

impl AsyncEdge {
    /// The three exports in section order: start, callback, return. This is
    /// the order of the edge's three link-time pointer words.
    pub fn exports(&self) -> [&str; 3] {
        [&self.start, &self.callback, &self.ret]
    }
}

/// One stream/future type entry (v3, meld#692).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncTypeEntry {
    /// 0 = stream, 1 = future.
    pub kind: u8,
    pub component: u32,
    pub elem_size: u32,
    pub elem_align: u32,
    /// The fused memory index, when `memory_present` = 1.
    pub memory: Option<u32>,
    /// `(module, field)` of each built-in import of this type.
    pub imports: Vec<(String, String)>,
}

/// A parsed `pulseengine:async-edges` section.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncEdges {
    pub version: u32,
    /// 0 for a v1 section, which has no `flags` field.
    pub flags: u32,
    pub max_subtasks: u32,
    pub max_waitable_sets: u32,
    pub max_events_per_set: u32,
    pub edges: Vec<AsyncEdge>,
    pub types: Vec<AsyncTypeEntry>,
}

fn refuse(what: impl std::fmt::Display) -> String {
    format!(
        "`{ASYNC_EDGES_SECTION_NAME}` custom section: {what}; synth carries this \
         section only when it can read every byte of it, so it refuses rather than \
         ship bytes a runtime may misread (#1786)"
    )
}

/// The section's payload, or `None` when the module has none. A module with
/// two sections of that name is refused: which one a runtime reads would be
/// its choice, not the producer's.
///
/// The input is a core module that already passed validation.
pub fn find_section(wasm: &[u8]) -> Result<Option<Vec<u8>>, String> {
    let mut found: Option<Vec<u8>> = None;
    for payload in wasmparser::Parser::new(0).parse_all(wasm) {
        let payload = payload.map_err(|e| refuse(format!("the module does not parse: {e}")))?;
        if let wasmparser::Payload::CustomSection(c) = payload
            && c.name() == ASYNC_EDGES_SECTION_NAME
        {
            if found.is_some() {
                return Err(refuse("the module carries the section twice"));
            }
            found = Some(c.data().to_vec());
        }
    }
    Ok(found)
}

/// Whether `wasm` carries at least one section of that name, read up to the
/// first payload that does not parse. For a path that refuses the section by
/// name before it validates the module: a malformed module keeps the refusal
/// it already had, and a section anywhere before the defect still refuses.
pub fn has_section(wasm: &[u8]) -> bool {
    wasmparser::Parser::new(0)
        .parse_all(wasm)
        .map_while(|p| p.ok())
        .any(|p| {
            matches!(p, wasmparser::Payload::CustomSection(c) if c.name() == ASYNC_EDGES_SECTION_NAME)
        })
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn u8(&mut self, field: &str) -> Result<u8, String> {
        let b = *self.bytes.get(self.pos).ok_or_else(|| {
            refuse(format!(
                "truncated: `{field}` needs 1 byte at offset {} of {}",
                self.pos,
                self.bytes.len()
            ))
        })?;
        self.pos += 1;
        Ok(b)
    }

    /// A minimal-encoding unsigned LEB128 that fits in 32 bits.
    fn uleb(&mut self, field: &str) -> Result<u32, String> {
        let start = self.pos;
        let mut value: u64 = 0;
        for i in 0..5 {
            let b = *self.bytes.get(self.pos).ok_or_else(|| {
                refuse(format!(
                    "truncated: `{field}` (uleb32 at offset {start}) runs past the end \
                     of the {}-byte section",
                    self.bytes.len()
                ))
            })?;
            self.pos += 1;
            if i == 4 && b & 0xf0 != 0 {
                return Err(refuse(format!(
                    "`{field}` (uleb32 at offset {start}) overflows 32 bits"
                )));
            }
            value |= u64::from(b & 0x7f) << (7 * i);
            if b & 0x80 == 0 {
                if i > 0 && b == 0 {
                    return Err(refuse(format!(
                        "`{field}` (uleb32 at offset {start}) is not minimally encoded \
                         ({} bytes for the value {value}); meld writes the minimal \
                         encoding",
                        i + 1
                    )));
                }
                return Ok(value as u32);
            }
        }
        Err(refuse(format!(
            "`{field}` (uleb32 at offset {start}) overflows 32 bits"
        )))
    }

    fn name(&mut self, field: &str) -> Result<String, String> {
        let len = self.uleb(&format!("{field} length"))? as usize;
        let start = self.pos;
        let end = start
            .checked_add(len)
            .filter(|&e| e <= self.bytes.len())
            .ok_or_else(|| {
                refuse(format!(
                    "truncated: `{field}` declares {len} bytes at offset {start}, past \
                     the end of the {}-byte section",
                    self.bytes.len()
                ))
            })?;
        let s = std::str::from_utf8(&self.bytes[start..end])
            .map_err(|_| refuse(format!("`{field}` at offset {start} is not UTF-8")))?;
        self.pos = end;
        Ok(s.to_string())
    }

    fn flag_byte(&mut self, field: &str) -> Result<u8, String> {
        let at = self.pos;
        let b = self.u8(field)?;
        if b > 1 {
            return Err(refuse(format!(
                "`{field}` at offset {at} is {b}; only 0 and 1 are defined"
            )));
        }
        Ok(b)
    }

    /// A count of records that each take at least `min_bytes`, refused when
    /// the rest of the section cannot hold that many (so a corrupt count
    /// cannot ask for a huge allocation).
    fn count(&mut self, field: &str, min_bytes: usize) -> Result<u32, String> {
        let at = self.pos;
        let n = self.uleb(field)?;
        let left = self.bytes.len() - self.pos;
        if (n as usize).saturating_mul(min_bytes) > left {
            return Err(refuse(format!(
                "truncated: `{field}` at offset {at} is {n}, but only {left} bytes follow"
            )));
        }
        Ok(n)
    }
}

/// Parse a `pulseengine:async-edges` payload strictly: versions 1, 2 and 3,
/// every field as meld writes it, nothing after the last field.
pub fn parse(bytes: &[u8]) -> Result<AsyncEdges, String> {
    let mut r = Reader { bytes, pos: 0 };
    let version = r.uleb("version")?;
    if !(1..=3).contains(&version) {
        return Err(refuse(format!(
            "unknown `version` {version} (synth reads versions 1, 2 and 3)"
        )));
    }
    let flags = if version >= 2 {
        let flags = r.uleb("flags")?;
        if flags & !FLAG_SINGLE_HANDLE_TABLE != 0 {
            return Err(refuse(format!(
                "`flags` is {flags:#x}: reserved bits 1-31 are set (only bit 0, the \
                 single handle table, is defined)"
            )));
        }
        flags
    } else {
        0
    };
    let max_edges = r.uleb("max_edges")?;
    let mut bound = |field: &str| -> Result<u32, String> {
        let v = r.uleb(field)?;
        if v == 0 {
            return Err(refuse(format!(
                "`{field}` is 0; the runtime sizes a fixed table from it and meld writes \
                 a value > 0"
            )));
        }
        Ok(v)
    };
    let max_subtasks = bound("max_subtasks")?;
    let max_waitable_sets = bound("max_waitable_sets")?;
    let max_events_per_set = bound("max_events_per_set")?;
    // An edge is at least 13 bytes: 2 ulebs, 5 empty names, 2 u8, 2 ulebs.
    let edge_count = r.count("edge_count", 13)?;
    if max_edges != edge_count {
        return Err(refuse(format!(
            "`max_edges` is {max_edges} but `edge_count` is {edge_count}; meld writes \
             them equal"
        )));
    }
    let mut edges = Vec::with_capacity(edge_count as usize);
    for i in 0..edge_count {
        let f = |name: &str| format!("edge[{i}].{name}");
        let caller = r.uleb(&f("caller"))?;
        let import_module = r.name(&f("import_module"))?;
        let import_field = r.name(&f("import_field"))?;
        let callee = r.uleb(&f("callee"))?;
        let start = r.name(&f("start"))?;
        let callback = r.name(&f("callback"))?;
        let ret = r.name(&f("return"))?;
        let param_kind = r.flag_byte(&f("param_kind"))?;
        let param_count = r.uleb(&f("param_count"))?;
        let retptr = r.flag_byte(&f("retptr"))?;
        let result_count = r.count(&f("result_count"), 1)?;
        let mut result_types = Vec::with_capacity(result_count as usize);
        for k in 0..result_count {
            let at = r.pos;
            let field = f(&format!("result_types[{k}]"));
            let t = r.u8(&field)?;
            if !(0x7c..=0x7f).contains(&t) {
                return Err(refuse(format!(
                    "`{field}` at offset {at} is {t:#04x}; only the core valtypes i32 \
                     (0x7f), i64 (0x7e), f32 (0x7d) and f64 (0x7c) are defined"
                )));
            }
            result_types.push(t);
        }
        edges.push(AsyncEdge {
            caller,
            import_module,
            import_field,
            callee,
            start,
            callback,
            ret,
            param_kind,
            param_count,
            retptr,
            result_types,
        });
    }
    // A type entry is at least 7 bytes.
    let type_count = r.count("type_count", 7)?;
    if version < 3 && type_count != 0 {
        return Err(refuse(format!(
            "`type_count` is {type_count} in a version {version} section; type entries \
             exist from version 3 (meld#692), and versions 1 and 2 write 0"
        )));
    }
    let mut types = Vec::with_capacity(type_count as usize);
    for i in 0..type_count {
        let f = |name: &str| format!("type[{i}].{name}");
        let kind = r.flag_byte(&f("kind"))?;
        let component = r.uleb(&f("component"))?;
        let elem_size = r.uleb(&f("elem_size"))?;
        let elem_align = r.uleb(&f("elem_align"))?;
        if elem_size == 0 && elem_align != 1 {
            return Err(refuse(format!(
                "`{}` is {elem_align} for an untyped element (`elem_size` 0); meld writes 1",
                f("elem_align")
            )));
        }
        if !elem_align.is_power_of_two() {
            return Err(refuse(format!(
                "`{}` is {elem_align}, which is not a power of two",
                f("elem_align")
            )));
        }
        let memory = match r.flag_byte(&f("memory_present"))? {
            1 => Some(r.uleb(&f("memory"))?),
            _ => None,
        };
        let adapter = r.name(&f("adapter"))?;
        if !adapter.is_empty() {
            return Err(refuse(format!(
                "`{}` is `{adapter}`; version 3 always writes it empty (copy the bytes), \
                 so a non-empty adapter belongs to a later format synth does not read",
                f("adapter")
            )));
        }
        let import_count = r.count(&f("import_count"), 2)?;
        let mut imports = Vec::with_capacity(import_count as usize);
        for j in 0..import_count {
            let module = r.name(&f(&format!("import[{j}].module")))?;
            let field = r.name(&f(&format!("import[{j}].field")))?;
            imports.push((module, field));
        }
        types.push(AsyncTypeEntry {
            kind,
            component,
            elem_size,
            elem_align,
            memory,
            imports,
        });
    }
    if r.pos != bytes.len() {
        return Err(refuse(format!(
            "{} trailing byte(s) after the last field (offset {} of {})",
            bytes.len() - r.pos,
            r.pos,
            bytes.len()
        )));
    }
    Ok(AsyncEdges {
        version,
        flags,
        max_subtasks,
        max_waitable_sets,
        max_events_per_set,
        edges,
        types,
    })
}

/// The facts of the module a section is checked against.
pub struct ModuleFacts<'a> {
    /// `(module, field)` of every FUNCTION import.
    pub function_imports: HashSet<(&'a str, &'a str)>,
    /// Every export name of a function DEFINED by the module.
    pub exported_functions: HashSet<&'a str>,
    /// Memories in the memory index space (imported + defined).
    pub memory_count: u32,
}

impl<'a> ModuleFacts<'a> {
    /// The facts of a decoded module.
    pub fn of(module: &'a crate::DecodedModule) -> Self {
        let function_imports = module
            .imports
            .iter()
            .filter(|i| matches!(i.kind, crate::ImportKind::Function(_)))
            .map(|i| (i.module.as_str(), i.name.as_str()))
            .collect();
        let exported_functions = module
            .functions
            .iter()
            .flat_map(|f| f.export_name.iter().chain(f.export_aliases.iter()))
            .map(String::as_str)
            .collect();
        let memory_count = (module.imported_memories.len() + module.memories.len()) as u32;
        Self {
            function_imports,
            exported_functions,
            memory_count,
        }
    }
}

impl AsyncEdges {
    /// Check every name and index the section refers to against the module
    /// that carries it.
    pub fn check_against(&self, m: &ModuleFacts<'_>) -> Result<(), String> {
        for (i, e) in self.edges.iter().enumerate() {
            if !m
                .function_imports
                .contains(&(e.import_module.as_str(), e.import_field.as_str()))
            {
                return Err(refuse(format!(
                    "edge[{i}] names the import `{}`::`{}`, which is not a function \
                     import of this module",
                    e.import_module, e.import_field
                )));
            }
            for (role, name) in ["start", "callback", "return"].iter().zip(e.exports()) {
                if !m.exported_functions.contains(name) {
                    return Err(refuse(format!(
                        "edge[{i}].{role} names the export `{name}`, which is not an \
                         exported function defined by this module"
                    )));
                }
            }
        }
        for (i, t) in self.types.iter().enumerate() {
            for (j, (module, field)) in t.imports.iter().enumerate() {
                if !m
                    .function_imports
                    .contains(&(module.as_str(), field.as_str()))
                {
                    return Err(refuse(format!(
                        "type[{i}].import[{j}] names `{module}`::`{field}`, which is not \
                         a function import of this module"
                    )));
                }
            }
            if let Some(mem) = t.memory
                && mem >= m.memory_count
            {
                return Err(refuse(format!(
                    "type[{i}].memory is {mem}, but the module has {} memor{}",
                    m.memory_count,
                    if m.memory_count == 1 { "y" } else { "ies" }
                )));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn uleb(out: &mut Vec<u8>, mut v: u32) {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                out.push(b);
                return;
            }
            out.push(b | 0x80);
        }
    }

    fn name(out: &mut Vec<u8>, s: &str) {
        uleb(out, s.len() as u32);
        out.extend_from_slice(s.as_bytes());
    }

    /// A one-edge section in the given version, laid out as meld's writer at
    /// that version lays it out; v3 carries one type entry.
    fn section(version: u32) -> Vec<u8> {
        let mut out = Vec::new();
        uleb(&mut out, version);
        if version >= 2 {
            uleb(&mut out, 1); // flags
        }
        for v in [1, 8, 4, 16, 1] {
            uleb(&mut out, v); // max_edges, bounds, edge_count
        }
        uleb(&mut out, 0);
        name(&mut out, "local:t/i");
        name(&mut out, "[async-lower]f");
        uleb(&mut out, 1);
        name(&mut out, "s");
        name(&mut out, "c");
        name(&mut out, "r");
        out.push(0);
        uleb(&mut out, 0);
        out.push(0);
        uleb(&mut out, 1);
        out.push(0x7f);
        if version == 3 {
            uleb(&mut out, 1);
            out.push(0); // stream
            uleb(&mut out, 0);
            uleb(&mut out, 4);
            uleb(&mut out, 4);
            out.push(1);
            uleb(&mut out, 0);
            name(&mut out, "");
            uleb(&mut out, 1);
            name(&mut out, "m");
            name(&mut out, "[stream-new-0]x");
        } else {
            uleb(&mut out, 0);
        }
        out
    }

    #[test]
    fn reads_each_frozen_version() {
        for v in 1..=3 {
            let s = parse(&section(v)).unwrap_or_else(|e| panic!("v{v}: {e}"));
            assert_eq!(s.version, v);
            assert_eq!(s.flags, if v == 1 { 0 } else { 1 });
            assert_eq!(s.edges.len(), 1);
            assert_eq!(s.edges[0].exports(), ["s", "c", "r"]);
            assert_eq!(s.edges[0].result_types, vec![0x7f]);
            assert_eq!(s.types.len(), usize::from(v == 3));
        }
    }

    #[test]
    fn uleb_edges() {
        let ok = |b: &[u8]| Reader { bytes: b, pos: 0 }.uleb("x");
        assert_eq!(ok(&[0x00]), Ok(0));
        assert_eq!(ok(&[0x80, 0x01]), Ok(128));
        assert_eq!(ok(&[0xff, 0xff, 0xff, 0xff, 0x0f]), Ok(u32::MAX));
        assert!(
            ok(&[0x80, 0x00])
                .unwrap_err()
                .contains("not minimally encoded")
        );
        assert!(
            ok(&[0xff, 0xff, 0xff, 0xff, 0x1f])
                .unwrap_err()
                .contains("overflows")
        );
        assert!(ok(&[0x80]).unwrap_err().contains("truncated"));
    }

    #[test]
    fn every_truncation_is_refused() {
        for v in 1..=3 {
            let s = section(v);
            for cut in 0..s.len() {
                let e = parse(&s[..cut]).unwrap_err();
                assert!(e.contains("truncated"), "v{v} cut {cut}: {e}");
            }
        }
    }

    /// `section(3)` with byte `at` replaced by `with`. Offsets in the v3
    /// section (every field before the names is one byte): bounds 3..=5,
    /// param_kind 40, retptr 42, result_types[0] 44, type_count 45, kind 46,
    /// elem_size 48, elem_align 49, memory_present 50.
    fn v3_with(at: usize, with: &[u8]) -> Vec<u8> {
        let mut b = section(3);
        b.splice(at..at + 1, with.iter().copied());
        b
    }

    /// The structural refusals the CLI negative controls do not each repeat
    /// (synth-cli/tests/async_edges_1786.rs covers the ones #1786 lists).
    #[test]
    fn every_undefined_value_is_refused_by_field() {
        let s3 = section(3);
        assert_eq!(s3[40..=46], [0, 0, 0, 1, 0x7f, 1, 0], "offsets moved");
        let mut v2_types = section(2);
        let tc = v2_types.len() - 1;
        v2_types[tc] = 1;
        v2_types.extend_from_slice(&[0; 7]);
        let cases: Vec<(Vec<u8>, &str)> = vec![
            (v3_with(3, &[0]), "`max_subtasks` is 0"),
            (v3_with(4, &[0]), "`max_waitable_sets` is 0"),
            (v3_with(5, &[0]), "`max_events_per_set` is 0"),
            (v3_with(40, &[2]), "`edge[0].param_kind` at offset 40 is 2"),
            (v3_with(42, &[2]), "`edge[0].retptr` at offset 42 is 2"),
            (
                v3_with(44, &[0x7b]),
                "`edge[0].result_types[0]` at offset 44 is 0x7b",
            ),
            (v2_types, "`type_count` is 1 in a version 2 section"),
            (v3_with(46, &[2]), "`type[0].kind` at offset 46 is 2"),
            (
                v3_with(49, &[3]),
                "`type[0].elem_align` is 3, which is not a power of two",
            ),
            (
                v3_with(49, &[0]),
                "`type[0].elem_align` is 0, which is not a power of two",
            ),
            (
                v3_with(50, &[2]),
                "`type[0].memory_present` at offset 50 is 2",
            ),
            (
                v3_with(9, &[0xff]),
                "`edge[0].import_module` at offset 9 is not UTF-8",
            ),
        ];
        for (bytes, needle) in cases {
            let e = parse(&bytes).unwrap_err();
            assert!(e.contains(needle), "want {needle:?}, got {e}");
            assert!(e.contains(ASYNC_EDGES_SECTION_NAME), "{e}");
        }
        // An untyped element must say align 1.
        let mut untyped = v3_with(48, &[0]);
        untyped[49] = 4;
        let e = parse(&untyped).unwrap_err();
        assert!(
            e.contains("`type[0].elem_align` is 4 for an untyped element"),
            "{e}"
        );
        untyped[49] = 1;
        assert!(parse(&untyped).is_ok(), "untyped stream, align 1, is valid");
    }

    #[test]
    fn has_section_and_find_section_agree() {
        let module = |extra: &[&[u8]]| {
            let mut m = b"\0asm\x01\0\0\0".to_vec();
            for data in extra {
                let mut body = Vec::new();
                uleb(&mut body, ASYNC_EDGES_SECTION_NAME.len() as u32);
                body.extend_from_slice(ASYNC_EDGES_SECTION_NAME.as_bytes());
                body.extend_from_slice(data);
                m.push(0);
                uleb(&mut m, body.len() as u32);
                m.extend_from_slice(&body);
            }
            m
        };
        assert!(!has_section(&module(&[])));
        assert_eq!(find_section(&module(&[])), Ok(None));
        let one = module(&[b"\x03"]);
        assert!(has_section(&one));
        assert_eq!(find_section(&one), Ok(Some(vec![3])));
        let two = module(&[b"\x03", b"\x03"]);
        assert!(has_section(&two));
        assert!(find_section(&two).unwrap_err().contains("twice"));
    }
}
