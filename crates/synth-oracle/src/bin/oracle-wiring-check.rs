//! `oracle-wiring-check` — Rust port of `scripts/oracle_wiring_check.py`
//! (gate the EXECUTION-ORACLE surface against CI wiring, #890/#910).
//!
//! The Python stays in the tree as the equivalence reference: stdout, exit
//! code, the `--json` file and the `$GITHUB_STEP_SUMMARY` file are meant to be
//! byte-identical. Behaviour is therefore a TRANSCRIPTION, quirks included;
//! see the per-helper notes for the Python semantics reproduced (universal
//! newlines in `read_text`, `str.splitlines`, `str.strip`, `repr`, `str()` of
//! JSON values, `json.dumps(indent=2, sort_keys=True)`, argparse, `int()`).
//!
//! The repo root is the CURRENT WORKING DIRECTORY (CI runs from the root).
//! `parse_decl` (the `# ci-checks:` grammar) is ported from
//! `scripts/oracle_run.py`, which the Python imports.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use regex::{Regex, RegexBuilder};

type R<T> = Result<T, String>;

const MIN_REASON_CHARS: usize = 20;
const RETIRED_DIR: &str = "scripts/repro/retired";
const RETIRED_SUFFIX: &str = ".retired";

/// The closed set of `manual` categories, already in `sorted()` order.
const MANUAL_CATEGORIES: [&str; 9] = [
    "external-input",
    "hardware",
    "measurement",
    "network",
    "red-first",
    "scratch",
    "slow",
    "superseded",
    "toolchain",
];

// ---------------------------------------------------------------------------
// Python string semantics
// ---------------------------------------------------------------------------

/// `str.isspace` for one char: Unicode White_Space plus \x1c-\x1f.
fn py_isspace(c: char) -> bool {
    c.is_whitespace() || ('\x1c'..='\x1f').contains(&c)
}

/// `str.strip()` with no argument.
fn py_strip(s: &str) -> &str {
    s.trim_matches(py_isspace)
}

/// `str.splitlines()` (no keepends): \n \r \r\n \x0b \x0c \x1c \x1d \x1e
/// \x85 U+2028 U+2029; no trailing empty element.
fn py_splitlines(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut it = s.char_indices().peekable();
    while let Some((i, c)) = it.next() {
        let is_sep = matches!(
            c,
            '\n' | '\r'
                | '\x0b'
                | '\x0c'
                | '\x1c'
                | '\x1d'
                | '\x1e'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        );
        if !is_sep {
            continue;
        }
        out.push(&s[start..i]);
        let mut end = i + c.len_utf8();
        if c == '\r'
            && let Some(&(j, '\n')) = it.peek()
        {
            it.next();
            end = j + 1;
        }
        start = end;
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

/// `bytes.decode("utf-8", errors="ignore")`: invalid bytes are DROPPED.
fn decode_ignore(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len());
    for chunk in bytes.utf8_chunks() {
        out.push_str(chunk.valid());
    }
    out
}

/// Universal-newline translation of a text-mode read: `\r\n` and lone `\r`
/// both become `\n`.
fn universal_newlines(s: &str) -> String {
    if !s.contains('\r') {
        return s.to_string();
    }
    s.replace("\r\n", "\n").replace('\r', "\n")
}

/// `pathlib.Path.read_text(errors="ignore")`.
fn read_text(path: &str) -> R<String> {
    let bytes = std::fs::read(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    Ok(universal_newlines(&decode_ignore(&bytes)))
}

fn is_nd(c: char) -> bool {
    if c.is_ascii() {
        return c.is_ascii_digit();
    }
    static ND: OnceLock<Regex> = OnceLock::new();
    let re = ND.get_or_init(|| Regex::new(r"^\p{Nd}$").expect("nd regex"));
    let mut buf = [0u8; 4];
    re.is_match(c.encode_utf8(&mut buf))
}

/// Numeric value of a Unicode decimal digit: every Nd run is a block of ten
/// starting at value 0, so the count of directly preceding Nd chars mod 10.
fn nd_value(c: char) -> u32 {
    if c.is_ascii() {
        return u32::from(c) - 48;
    }
    let mut n = 0u32;
    let mut cp = u32::from(c);
    while cp > 0 {
        cp -= 1;
        match char::from_u32(cp) {
            Some(p) if is_nd(p) => n += 1,
            _ => break,
        }
    }
    n % 10
}

/// `int(s)` for a Python str: surrounding whitespace, optional sign, decimal
/// digits (any Unicode Nd) with single underscores between digits. Values
/// beyond i128 saturate (Python ints are unbounded; not reachable in practice).
fn py_int(s: &str) -> Option<i128> {
    let t = py_strip(s);
    let (neg, body) = match t.chars().next()? {
        '+' => (false, &t[1..]),
        '-' => (true, &t[1..]),
        _ => (false, t),
    };
    if body.is_empty() {
        return None;
    }
    let mut acc: i128 = 0;
    let mut prev_us = true; // a leading underscore is invalid
    for c in body.chars() {
        if c == '_' {
            if prev_us {
                return None;
            }
            prev_us = true;
            continue;
        }
        if !is_nd(c) {
            return None;
        }
        prev_us = false;
        acc = acc
            .saturating_mul(10)
            .saturating_add(i128::from(nd_value(c)));
    }
    if prev_us {
        return None; // trailing underscore
    }
    Some(if neg { -acc } else { acc })
}

fn is_printable(c: char) -> bool {
    if c.is_ascii() {
        return (' '..='~').contains(&c);
    }
    static NP: OnceLock<Regex> = OnceLock::new();
    let re = NP.get_or_init(|| {
        Regex::new(r"^[\p{Cc}\p{Cf}\p{Co}\p{Cn}\p{Zl}\p{Zp}\p{Zs}]$").expect("np regex")
    });
    let mut buf = [0u8; 4];
    !re.is_match(c.encode_utf8(&mut buf))
}

/// `repr(str)`.
fn py_repr(s: &str) -> String {
    let q = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(q);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c == q => {
                out.push('\\');
                out.push(c);
            }
            c if c < ' ' || c == '\x7f' => out.push_str(&format!("\\x{:02x}", u32::from(c))),
            c if is_printable(c) => out.push(c),
            c => {
                let cp = u32::from(c);
                if cp <= 0xff {
                    out.push_str(&format!("\\x{cp:02x}"));
                } else if cp <= 0xffff {
                    out.push_str(&format!("\\u{cp:04x}"));
                } else {
                    out.push_str(&format!("\\U{cp:08x}"));
                }
            }
        }
    }
    out.push(q);
    out
}

/// `repr(float)`.
fn py_float_repr(f: f64) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    if f.is_infinite() {
        return if f < 0.0 { "-inf".into() } else { "inf".into() };
    }
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let sign = if f < 0.0 { "-" } else { "" };
    let e = format!("{:e}", f.abs());
    let (mant, exp) = e.split_once('e').expect("exp form");
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let n = digits.len() as i32;
    let decpt: i32 = exp.parse::<i32>().expect("exp") + 1;
    let body = if decpt <= -4 || decpt > 16 {
        let x = decpt - 1;
        let m = if n > 1 {
            format!("{}.{}", &digits[..1], &digits[1..])
        } else {
            digits.clone()
        };
        format!("{m}e{}{:02}", if x < 0 { '-' } else { '+' }, x.abs())
    } else if decpt <= 0 {
        format!("0.{}{}", "0".repeat((-decpt) as usize), digits)
    } else if decpt >= n {
        format!("{}{}.0", digits, "0".repeat((decpt - n) as usize))
    } else {
        format!(
            "{}.{}",
            &digits[..decpt as usize],
            &digits[decpt as usize..]
        )
    };
    format!("{sign}{body}")
}

// ---------------------------------------------------------------------------
// JSON values read from rivet (document order kept; ints kept as text)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum V {
    Null,
    Bool(bool),
    Int(String),
    Float(f64),
    Str(String),
    List(Vec<V>),
    Dict(Vec<(String, V)>),
}

impl V {
    /// Python truthiness.
    fn truthy(&self) -> bool {
        match self {
            V::Null => false,
            V::Bool(b) => *b,
            V::Int(s) => s != "0",
            V::Float(f) => *f != 0.0,
            V::Str(s) => !s.is_empty(),
            V::List(l) => !l.is_empty(),
            V::Dict(d) => !d.is_empty(),
        }
    }
    fn get(&self, key: &str) -> Option<&V> {
        match self {
            V::Dict(d) => d.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
}

/// `repr(v)`.
fn v_repr(v: &V) -> String {
    match v {
        V::Null => "None".into(),
        V::Bool(true) => "True".into(),
        V::Bool(false) => "False".into(),
        V::Int(s) => s.clone(),
        V::Float(f) => py_float_repr(*f),
        V::Str(s) => py_repr(s),
        V::List(l) => format!("[{}]", l.iter().map(v_repr).collect::<Vec<_>>().join(", ")),
        V::Dict(d) => format!(
            "{{{}}}",
            d.iter()
                .map(|(k, v)| format!("{}: {}", py_repr(k), v_repr(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// `str(v)`.
fn py_str(v: &V) -> String {
    match v {
        V::Str(s) => s.clone(),
        other => v_repr(other),
    }
}

struct JP<'a> {
    b: &'a [u8],
    i: usize,
}

impl JP<'_> {
    fn ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }
    fn err<T>(&self, m: &str) -> R<T> {
        Err(format!("internal: bad rivet JSON at byte {}: {m}", self.i))
    }
    fn value(&mut self) -> R<V> {
        self.ws();
        match self.b.get(self.i) {
            None => self.err("eof"),
            Some(b'{') => {
                self.i += 1;
                let mut d: Vec<(String, V)> = Vec::new();
                self.ws();
                if self.b.get(self.i) == Some(&b'}') {
                    self.i += 1;
                    return Ok(V::Dict(d));
                }
                loop {
                    self.ws();
                    let k = self.string()?;
                    self.ws();
                    if self.b.get(self.i) != Some(&b':') {
                        return self.err("colon");
                    }
                    self.i += 1;
                    let v = self.value()?;
                    // Python dict: a repeated key keeps its first position,
                    // takes the last value.
                    if let Some(slot) = d.iter_mut().find(|(kk, _)| *kk == k) {
                        slot.1 = v;
                    } else {
                        d.push((k, v));
                    }
                    self.ws();
                    match self.b.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            return Ok(V::Dict(d));
                        }
                        _ => return self.err("object"),
                    }
                }
            }
            Some(b'[') => {
                self.i += 1;
                let mut l = Vec::new();
                self.ws();
                if self.b.get(self.i) == Some(&b']') {
                    self.i += 1;
                    return Ok(V::List(l));
                }
                loop {
                    l.push(self.value()?);
                    self.ws();
                    match self.b.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            return Ok(V::List(l));
                        }
                        _ => return self.err("array"),
                    }
                }
            }
            Some(b'"') => Ok(V::Str(self.string()?)),
            Some(b't') if self.b[self.i..].starts_with(b"true") => {
                self.i += 4;
                Ok(V::Bool(true))
            }
            Some(b'f') if self.b[self.i..].starts_with(b"false") => {
                self.i += 5;
                Ok(V::Bool(false))
            }
            Some(b'n') if self.b[self.i..].starts_with(b"null") => {
                self.i += 4;
                Ok(V::Null)
            }
            Some(_) => {
                let st = self.i;
                while self.i < self.b.len()
                    && matches!(
                        self.b[self.i],
                        b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9'
                    )
                {
                    self.i += 1;
                }
                let t = std::str::from_utf8(&self.b[st..self.i]).unwrap_or("");
                if t.is_empty() {
                    return self.err("value");
                }
                if t.contains(['.', 'e', 'E']) {
                    t.parse::<f64>()
                        .map(V::Float)
                        .or_else(|_| self.err("float"))
                } else {
                    let t = if t == "-0" { "0" } else { t };
                    Ok(V::Int(t.to_string()))
                }
            }
        }
    }
    fn hex4(&mut self) -> R<u32> {
        let h = self
            .b
            .get(self.i..self.i + 4)
            .and_then(|s| std::str::from_utf8(s).ok())
            .and_then(|s| u32::from_str_radix(s, 16).ok());
        match h {
            Some(v) => {
                self.i += 4;
                Ok(v)
            }
            None => self.err("\\u escape"),
        }
    }
    fn string(&mut self) -> R<String> {
        if self.b.get(self.i) != Some(&b'"') {
            return self.err("string");
        }
        self.i += 1;
        let mut out: Vec<u8> = Vec::new();
        loop {
            let Some(&c) = self.b.get(self.i) else {
                return self.err("unterminated string");
            };
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let Some(&e) = self.b.get(self.i) else {
                        return self.err("escape");
                    };
                    self.i += 1;
                    let ch: char = match e {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\x08',
                        b'f' => '\x0c',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xd800..0xdc00).contains(&hi)
                                && self.b[self.i..].starts_with(b"\\u")
                            {
                                self.i += 2;
                                let lo = self.hex4()?;
                                0x10000 + ((hi - 0xd800) << 10) + (lo.wrapping_sub(0xdc00) & 0x3ff)
                            } else {
                                hi
                            };
                            char::from_u32(cp).unwrap_or('\u{fffd}')
                        }
                        _ => return self.err("bad escape"),
                    };
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                _ => out.push(c),
            }
        }
        String::from_utf8(out).map_err(|_| "internal: bad utf-8 in rivet JSON".to_string())
    }
}

fn parse_json(text: &str) -> R<V> {
    let mut p = JP {
        b: text.as_bytes(),
        i: 0,
    };
    let v = p.value()?;
    p.ws();
    if p.i != p.b.len() {
        return p.err("trailing data");
    }
    Ok(v)
}

/// `rivet_yaml.load_text(text, name=name)`: exactly what `rivet yaml to-json
/// --compact -` does (`convert` in rivet-cli/src/yaml_cmd.rs), in-process.
/// Err = rivet REFUSED the document (message already `name:line:col: msg`).
fn load_yaml(text: &str, name: &str) -> Result<V, String> {
    let refuse = |msg: String| -> String {
        let m = py_strip(&msg.replace("<stdin>", name)).to_string();
        if m.is_empty() {
            format!("{name}: rivet refused the document (no message)")
        } else {
            m
        }
    };
    let value: rivet_yaml::Value = rivet_yaml::from_str(text).map_err(|e| {
        refuse(match e.location() {
            Some(loc) => format!(
                "<stdin>:{}:{}: {}",
                loc.line,
                loc.column,
                e.message_without_location()
            ),
            None => format!("<stdin>: {e}"),
        })
    })?;
    let json =
        rivet_yaml::json::to_json(&value, false).map_err(|e| refuse(format!("<stdin>: {e}")))?;
    parse_json(&json).map_err(|e| format!("{name}: {e}"))
}

// ---------------------------------------------------------------------------
// json.dumps(obj, indent=2, sort_keys=True) writer for the output record
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum J {
    Null,
    Int(i128),
    Str(String),
    List(Vec<J>),
    Obj(BTreeMap<String, J>),
}

fn json_str(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            c => {
                let mut units = [0u16; 2];
                for u in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{u:04x}"));
                }
            }
        }
    }
    out.push('"');
}

fn dumps_into(j: &J, depth: usize, out: &mut String) {
    match j {
        J::Null => out.push_str("null"),
        J::Int(i) => out.push_str(&i.to_string()),
        J::Str(s) => json_str(s, out),
        J::List(l) => {
            if l.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push_str("[\n");
            for (i, v) in l.iter().enumerate() {
                if i > 0 {
                    out.push_str(",\n");
                }
                out.push_str(&"  ".repeat(depth + 1));
                dumps_into(v, depth + 1, out);
            }
            out.push('\n');
            out.push_str(&"  ".repeat(depth));
            out.push(']');
        }
        J::Obj(m) => {
            if m.is_empty() {
                out.push_str("{}");
                return;
            }
            out.push_str("{\n");
            for (i, (k, v)) in m.iter().enumerate() {
                if i > 0 {
                    out.push_str(",\n");
                }
                out.push_str(&"  ".repeat(depth + 1));
                json_str(k, out);
                out.push_str(": ");
                dumps_into(v, depth + 1, out);
            }
            out.push('\n');
            out.push_str(&"  ".repeat(depth));
            out.push('}');
        }
    }
}

/// `json.dumps(j, indent=2, sort_keys=True)`.
fn dumps(j: &J) -> String {
    let mut s = String::new();
    dumps_into(j, 0, &mut s);
    s
}

// ---------------------------------------------------------------------------
// Regexes. Python's `\s` is `str.isspace` (adds \x1c-\x1f over Rust's); its
// `\w` is isalnum + `_` (no combining marks, unlike Rust's).
// ---------------------------------------------------------------------------

const S: &str = r"[\s\x1c-\x1f]*";
const S1: &str = r"[\s\x1c-\x1f]+";
const WORD: &str = r"[\p{L}\p{N}_]";

fn is_word(c: char) -> bool {
    static W: OnceLock<Regex> = OnceLock::new();
    let re = W.get_or_init(|| Regex::new(&format!("^{WORD}$")).expect("word regex"));
    let mut buf = [0u8; 4];
    re.is_match(c.encode_utf8(&mut buf))
}

fn rx(p: &str) -> Regex {
    Regex::new(p).unwrap_or_else(|e| panic!("internal regex {p}: {e}"))
}

struct Res {
    status: Regex,
    placeholder: Regex,
    shrink: Regex,
    shrink_body: Regex,
    ck_decl: Regex,
    ck_stdout: Regex,
    ck_num: Regex,
    dangling: Regex,
}

fn res() -> &'static Res {
    static R_: OnceLock<Res> = OnceLock::new();
    R_.get_or_init(|| Res {
        status: rx(&format!(
            r"(?m)^#{S}ci-status:{S}(?P<status>[A-Za-z-]+)(?:{S}\((?P<category>[a-z-]+)\))?{S}(?:[-—:]+{S}(?P<reason>.*))?$"
        )),
        placeholder: rx(&format!(
            r"(?i)^{S}(todo|tbd|t\.b\.d\.?|n/?a|xxx|fixme|-+){S}$"
        )),
        shrink: rx(&format!(r"(?m)^#{S}ci-checks-shrink:{S}(?P<body>.*)$")),
        shrink_body: rx(&format!(
            r"^emulations{S1}(?P<frm>\d+){S}->{S}(?P<to>\d+){S}[-—:]+{S}(?P<reason>.*)$"
        )),
        // `\b` after the mode is applied by hand (see `ck_decls`).
        ck_decl: rx(&format!(
            r"(?m)^#{S}ci-checks:{S}(?P<mode>emulations|wasmtime|compiles|stdout|none)(?P<tail>{S}(?P<rest>.*))$"
        )),
        ck_stdout: rx(&format!(
            r"^/(?P<rx>.+)/{S}>={S}(?P<min>\d+){S}$"
        )),
        ck_num: rx(&format!(r"^>={S}(?P<min>\d+){S}$")),
        dangling: rx(&format!(r"scripts/repro/({WORD}|[.\-])+")),
    })
}

fn placeholder(s: &str) -> bool {
    res().placeholder.is_match(s)
}

/// Python `len(s)`.
fn plen(s: &str) -> usize {
    s.chars().count()
}

// ---------------------------------------------------------------------------
// oracle_run.parse_decl
// ---------------------------------------------------------------------------

struct Decl {
    mode: String,
    minimum: i128,
}

/// The `# ci-checks:` matches, with `\b` after the mode applied as Python
/// does (word = isalnum or `_`).
fn ck_decls(text: &str) -> Vec<regex::Captures<'_>> {
    res()
        .ck_decl
        .captures_iter(text)
        .filter(|c| {
            let end = c.name("mode").map_or(0, |m| m.end());
            text[end..].chars().next().is_none_or(|n| !is_word(n))
        })
        .collect()
}

fn parse_decl(text: &str, rel: &str) -> Result<Decl, String> {
    let decls = ck_decls(text);
    if decls.is_empty() {
        return Err(format!(
            "{rel}: no `# ci-checks:` header. Every oracle must declare what it \
             attests: `emulations >= N` | `wasmtime >= N` | \
             `stdout /<rx with one int group>/ >= N` | `none — <reason>`."
        ));
    }
    if decls.len() > 1 {
        return Err(format!(
            "{rel}: {} `# ci-checks:` lines — exactly one is allowed",
            decls.len()
        ));
    }
    let m = &decls[0];
    let mode = m.name("mode").map_or("", |x| x.as_str());
    let rest = py_strip(m.name("rest").map_or("", |x| x.as_str()));

    if mode == "none" {
        let reason = py_strip(rest.trim_start_matches(['-', '—', ':', ' ']));
        if plen(reason) < MIN_REASON_CHARS {
            return Err(format!(
                "{rel}: `ci-checks: none` needs a REAL reason \
                 (>= {MIN_REASON_CHARS} chars) saying what cannot be bound; \
                 got {}",
                py_repr(reason)
            ));
        }
        return Ok(Decl {
            mode: "none".into(),
            minimum: 0,
        });
    }

    if mode == "stdout" {
        let Some(sm) = res().ck_stdout.captures(rest) else {
            return Err(format!(
                "{rel}: `ci-checks: stdout` wants `/<regex>/ >= N`; got {}",
                py_repr(rest)
            ));
        };
        let user = match RegexBuilder::new(&sm["rx"]).multi_line(true).build() {
            Ok(r) => r,
            Err(e) => {
                // The one accepted difference from the reference: the error
                // WORDING (Python's `re.error` vs the `regex` crate). Python's is
                // one line; the crate's spans several (the pattern and a caret),
                // so it is folded onto one line to keep the report's line
                // structure identical.
                let one_line = e
                    .to_string()
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ");
                return Err(format!(
                    "{rel}: `ci-checks: stdout` regex does not compile: {one_line}"
                ));
            }
        };
        let groups = user.captures_len() - 1;
        if groups != 1 {
            return Err(format!(
                "{rel}: `ci-checks: stdout` regex must have EXACTLY ONE capture \
                 group holding the count (got {groups}) — a pattern with no \
                 group asserts a happy-path STRING, not that anything ran."
            ));
        }
        return Ok(Decl {
            mode: "stdout".into(),
            minimum: py_int(&sm["min"]).unwrap_or(0),
        });
    }

    let Some(nm) = res().ck_num.captures(rest) else {
        return Err(format!(
            "{rel}: `ci-checks: {mode}` wants `>= N`; got {}",
            py_repr(rest)
        ));
    };
    Ok(Decl {
        mode: mode.to_string(),
        minimum: py_int(&nm["min"]).unwrap_or(0),
    })
}

// ---------------------------------------------------------------------------
// The gate
// ---------------------------------------------------------------------------

struct Rec {
    script: String,
    status: String,
    undeclared: bool,
    category: Option<String>,
    reason: String,
    workflows: Vec<String>,
    checks: Option<(String, i128)>,
}

impl Rec {
    fn to_j(&self) -> J {
        let mut m = BTreeMap::new();
        m.insert("script".into(), J::Str(self.script.clone()));
        m.insert("status".into(), J::Str(self.status.clone()));
        m.insert(
            "workflows".into(),
            J::List(self.workflows.iter().cloned().map(J::Str).collect()),
        );
        if !self.undeclared {
            m.insert(
                "category".into(),
                self.category.clone().map_or(J::Null, J::Str),
            );
            m.insert("reason".into(), J::Str(self.reason.clone()));
            if let Some((mode, floor)) = &self.checks {
                m.insert("checks_mode".into(), J::Str(mode.clone()));
                m.insert("checks_floor".into(), J::Int(*floor));
            }
        }
        J::Obj(m)
    }
}

fn basename(p: &str) -> &str {
    p.rsplit('/').next().unwrap_or(p)
}

fn listing(dir: &str) -> Vec<String> {
    match std::fs::read_dir(dir) {
        Ok(rd) => rd
            .filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect(),
        Err(_) => Vec::new(),
    }
}

/// `glob.glob(dir/*suffix ...)`, sorted: `*` never matches a leading dot.
fn glob_sorted(dir: &str, suffixes: &[&str]) -> Vec<String> {
    let mut v: Vec<String> = listing(dir)
        .into_iter()
        .filter(|n| !n.starts_with('.') && suffixes.iter().any(|s| n.ends_with(s)))
        .map(|n| format!("{dir}/{n}"))
        .collect();
    v.sort();
    v
}

/// The EXECUTABLE text of one workflow step (see the Python docstring).
fn step_chunks(st: &V, chunks: &mut Vec<String>) -> R<()> {
    let V::Dict(_) = st else {
        return Ok(());
    };
    if let Some(V::Str(run)) = st.get("run") {
        for line in py_splitlines(run) {
            let code = line.split('#').next().unwrap_or("");
            if py_strip(code).is_empty() {
                continue;
            }
            if pure_echo(code) && !["|", "&&", ";", "$("].iter().any(|t| code.contains(t)) {
                continue;
            }
            chunks.push(code.to_string());
        }
    }
    for block in ["with", "env"] {
        if let Some(b) = st.get(block)
            && b.truthy()
        {
            match b {
                V::Dict(d) => {
                    for (_, v) in d {
                        chunks.push(py_str(v));
                    }
                }
                _ => return Err(format!("AttributeError: step `{block}` has no .values()")),
            }
        }
    }
    Ok(())
}

/// `re.match(r"\s*echo\b", code)`.
fn pure_echo(code: &str) -> bool {
    let t = code.trim_start_matches(|c: char| py_isspace(c));
    match t.strip_prefix("echo") {
        Some(rest) => rest.chars().next().is_none_or(|n| !is_word(n)),
        None => false,
    }
}

type Surface = (Vec<(String, String)>, Vec<(String, String)>);

fn executable_surface(workflows: &[String]) -> R<Surface> {
    let mut surface = Vec::new();
    let mut raw = Vec::new();
    for w in workflows {
        let name = basename(w).to_string();
        let text = read_text(w)?;
        let doc = load_yaml(&text, &name)
            .map_err(|exc| format!("RuntimeError: workflow {name} does not parse: {exc}"))?;
        let doc = if doc.truthy() { doc } else { V::Dict(vec![]) };
        if !matches!(doc, V::Dict(_)) {
            return Err("AttributeError: workflow document has no .get()".into());
        }
        let mut chunks: Vec<String> = Vec::new();
        let jobs = doc.get("jobs").cloned().unwrap_or(V::Null);
        if jobs.truthy() {
            let V::Dict(jobs) = jobs else {
                return Err("AttributeError: `jobs` has no .values()".into());
            };
            for (_, job) in &jobs {
                let V::Dict(_) = job else { continue };
                if let Some(steps) = job.get("steps")
                    && steps.truthy()
                {
                    match steps {
                        V::List(l) => {
                            for st in l {
                                step_chunks(st, &mut chunks)?;
                            }
                        }
                        // iterating a dict yields its (string) keys, a str its
                        // chars: neither is a dict step.
                        V::Dict(_) | V::Str(_) => {}
                        _ => return Err("TypeError: `steps` is not iterable".into()),
                    }
                }
                if let Some(env) = job.get("env")
                    && env.truthy()
                {
                    match env {
                        V::Dict(d) => {
                            for (_, v) in d {
                                chunks.push(py_str(v));
                            }
                        }
                        _ => return Err("AttributeError: job `env` has no .values()".into()),
                    }
                }
            }
        }
        surface.push((name.clone(), chunks.join("\n")));
        raw.push((name, text));
    }
    Ok((surface, raw))
}

const MATRIX_DATA: &str = ".github/oracle-matrix.yaml";
const MATRIX_ENV: &str = "ORACLE_SCRIPT";
const MATRIX_VALUE: &str = "${{ matrix.script }}";

/// `matrix_scripts(root)`: the `script` paths the data file lists; empty when
/// it is absent; never fails on shape; an unparsable file is a hard error.
fn matrix_scripts() -> R<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    if !Path::new(MATRIX_DATA).is_file() {
        return Ok(out);
    }
    let text = read_text(MATRIX_DATA)?;
    let doc = load_yaml(&text, MATRIX_DATA)
        .map_err(|exc| format!("RuntimeError: {MATRIX_DATA} does not parse: {exc}"))?;
    if let Some(V::List(items)) = doc.get("oracles") {
        for e in items {
            if let Some(V::Str(s)) = e.get("script") {
                out.insert(s.clone());
            }
        }
    }
    Ok(out)
}

/// `matrix_runners(workflows, wf_text)`: workflow filenames whose executable
/// surface names the data file AND that hold a step with
/// `env: {ORACLE_SCRIPT: "${{ matrix.script }}"}` whose executable `run:` text
/// uses `"$ORACLE_SCRIPT"`.
fn matrix_runners(workflows: &[String], wf_text: &[(String, String)]) -> R<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    let needle = format!("\"${MATRIX_ENV}\"");
    for w in workflows {
        let name = basename(w).to_string();
        let surface = wf_text
            .iter()
            .find(|(n, _)| *n == name)
            .map_or("", |(_, t)| t.as_str());
        if !surface.contains(MATRIX_DATA) {
            continue;
        }
        let doc =
            load_yaml(&read_text(w)?, &name).map_err(|exc| format!("RivetYamlError: {exc}"))?;
        let Some(V::Dict(jobs)) = doc.get("jobs") else {
            continue;
        };
        for (_, job) in jobs {
            let Some(V::List(steps)) = job.get("steps") else {
                continue;
            };
            for st in steps {
                if !matches!(st, V::Dict(_)) {
                    continue;
                }
                let env_ok = matches!(
                    st.get("env").and_then(|e| e.get(MATRIX_ENV)),
                    Some(V::Str(v)) if v == MATRIX_VALUE
                );
                if !env_ok {
                    continue;
                }
                let run_only = V::Dict(vec![(
                    "run".to_string(),
                    st.get("run").cloned().unwrap_or(V::Null),
                )]);
                let mut chunks = Vec::new();
                step_chunks(&run_only, &mut chunks)?;
                if chunks.iter().any(|c| c.contains(&needle)) {
                    out.insert(name.clone());
                }
            }
        }
    }
    Ok(out)
}

fn classify(scripts: &[String], workflows: &[String]) -> R<(Vec<Rec>, Vec<String>)> {
    let (wf_text, wf_raw) = executable_surface(workflows)?;
    let listed = matrix_scripts()?;
    let runners = if listed.is_empty() {
        BTreeSet::new()
    } else {
        matrix_runners(workflows, &wf_text)?
    };
    let mut records = Vec::new();
    let mut fails: Vec<String> = Vec::new();
    for path in scripts {
        let rel = path.clone();
        let name = basename(path);
        let text = read_text(path)?;
        let mut refs: Vec<String> = wf_text
            .iter()
            .filter(|(_, t)| t.contains(name))
            .map(|(w, _)| w.clone())
            .collect();
        refs.sort();
        if listed.contains(&rel) {
            refs.extend(runners.iter().cloned());
            refs.sort();
            refs.dedup();
        }

        let decls: Vec<regex::Captures> = res().status.captures_iter(&text).collect();
        if decls.is_empty() {
            fails.push(format!(
                "{rel}: UNDECLARED — add a `# ci-status:` header line \
                 (wired | manual (<category>) — reason | unwired — reason). \
                 An oracle nothing runs must SAY so."
            ));
            records.push(Rec {
                script: rel,
                status: "undeclared".into(),
                undeclared: true,
                category: None,
                reason: String::new(),
                workflows: refs,
                checks: None,
            });
            continue;
        }
        if decls.len() > 1 {
            fails.push(format!(
                "{rel}: {} `# ci-status:` lines — exactly one is allowed",
                decls.len()
            ));
        }
        let m = &decls[0];
        let status = m["status"].to_lowercase();
        let category = m
            .name("category")
            .map(|c| c.as_str().to_lowercase())
            .filter(|c| !c.is_empty());
        let reason = py_strip(m.name("reason").map_or("", |r| r.as_str())).to_string();

        let mut rec = Rec {
            script: rel.clone(),
            status: status.clone(),
            undeclared: false,
            category: category.clone(),
            reason: reason.clone(),
            workflows: refs.clone(),
            checks: None,
        };

        if status == "wired" {
            match parse_decl(&text, &rel) {
                Err(err) => fails.push(err),
                Ok(d) => rec.checks = Some((d.mode, d.minimum)),
            }
        }

        if status == "wired" {
            if refs.is_empty() {
                let mentioned: Vec<&str> = wf_raw
                    .iter()
                    .filter(|(_, t)| t.contains(name))
                    .map(|(w, _)| w.as_str())
                    .collect();
                let where_ = if mentioned.is_empty() {
                    String::new()
                } else {
                    format!(
                        " It IS mentioned in {}, but only in a \
                         COMMENT or a bare `echo` — neither runs an oracle.",
                        mentioned.join(", ")
                    )
                };
                fails.push(format!(
                    "{rel}: declares `wired` but NO workflow STEP runs it — \
                     the gate is INERT.{where_} Wire it in .github/workflows/, \
                     or downgrade the declaration to `unwired`/`manual`."
                ));
            }
            if let Some(c) = &category {
                fails.push(format!(
                    "{rel}: `wired` takes no category (got {})",
                    py_repr(c)
                ));
            }
        } else if status == "manual" || status == "unwired" {
            if !refs.is_empty() {
                fails.push(format!(
                    "{rel}: declares `{status}` but IS referenced by \
                     {} — flip the declaration to `wired`.",
                    refs.join(", ")
                ));
            }
            if reason.is_empty() || placeholder(&reason) || plen(&reason) < MIN_REASON_CHARS {
                fails.push(format!(
                    "{rel}: `{status}` needs a REAL reason (>= {MIN_REASON_CHARS} \
                     chars, not a placeholder); got {}",
                    py_repr(&reason)
                ));
            }
            if status == "manual" {
                match &category {
                    None => fails.push(format!(
                        "{rel}: `manual` needs a category: {}",
                        MANUAL_CATEGORIES.join(", ")
                    )),
                    Some(c) if !MANUAL_CATEGORIES.contains(&c.as_str()) => {
                        fails.push(format!(
                            "{rel}: unknown manual category {} — \
                             allowed: {}",
                            py_repr(c),
                            MANUAL_CATEGORIES.join(", ")
                        ));
                    }
                    Some(_) => {}
                }
            } else if let Some(c) = &category {
                fails.push(format!(
                    "{rel}: `unwired` takes no category (got {})",
                    py_repr(c)
                ));
            }
        } else {
            fails.push(format!(
                "{rel}: unknown ci-status {} — \
                 expected wired | manual | unwired",
                py_repr(&status)
            ));
        }
        records.push(rec);
    }

    // Reverse direction: a workflow STEP may not run a repro script that is gone.
    let mut on_disk: std::collections::BTreeSet<String> =
        scripts.iter().map(|p| basename(p).to_string()).collect();
    for n in listing("scripts/repro") {
        if !n.starts_with('.') {
            on_disk.insert(n);
        }
    }
    let exec_blob = wf_text
        .iter()
        .map(|(_, t)| t.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    let refs_found: std::collections::BTreeSet<&str> = res()
        .dangling
        .find_iter(&exec_blob)
        .map(|m| &m.as_str()["scripts/repro/".len()..])
        .collect();
    for r in refs_found {
        if !on_disk.contains(r) {
            fails.push(format!(
                ".github/workflows: references scripts/repro/{r}, which does \
                 NOT exist — dangling CI step"
            ));
        }
    }
    Ok((records, fails))
}

fn emulation_floor_of(text: &str) -> Option<i128> {
    let decls: Vec<regex::Captures> = res().status.captures_iter(text).collect();
    if decls.len() != 1 || decls[0]["status"].to_lowercase() != "wired" {
        return None;
    }
    match parse_decl(text, "-") {
        Ok(d) if d.mode == "emulations" => Some(d.minimum),
        _ => None,
    }
}

/// (from, to, reason) per well-formed `ci-checks-shrink:` line, plus failures.
fn parse_shrinks(text: &str, rel: &str) -> (Vec<(i128, i128)>, Vec<String>) {
    let mut out: Vec<(i128, i128)> = Vec::new();
    let mut fails: Vec<String> = Vec::new();
    for m in res().shrink.captures_iter(text) {
        let body = py_strip(&m["body"]);
        let Some(b) = res().shrink_body.captures(body) else {
            fails.push(format!(
                "{rel}: malformed `ci-checks-shrink:` line {} — \
                 want `# ci-checks-shrink: emulations <from> -> <to> — <reason>`",
                py_repr(m.get(0).map_or("", |x| x.as_str()))
            ));
            continue;
        };
        let reason = py_strip(&b["reason"]);
        if plen(reason) < MIN_REASON_CHARS || placeholder(reason) {
            fails.push(format!(
                "{rel}: `ci-checks-shrink:` needs a REAL reason \
                 (>= {MIN_REASON_CHARS} chars, not a placeholder); got {}",
                py_repr(reason)
            ));
            continue;
        }
        out.push((
            py_int(&b["frm"]).unwrap_or(0),
            py_int(&b["to"]).unwrap_or(0),
        ));
    }
    if out.len() + fails.len() > 1 {
        fails.push(format!(
            "{rel}: {} `ci-checks-shrink:` lines — at most \
             one is allowed (it names the ONE transition it authorises)",
            out.len() + fails.len()
        ));
    }
    (out, fails)
}

struct Cmd {
    code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

/// `_git`: `git -C <root> args...` (root is the CWD).
fn git(args: &[&str], input: Option<&[u8]>) -> R<Cmd> {
    let mut c = Command::new("git");
    c.arg("-C").arg(".").args(args);
    c.stdin(if input.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    });
    c.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = c.spawn().map_err(|e| format!("cannot run git: {e}"))?;
    let stdin = child.stdin.take();
    let data = input.map(|b| b.to_vec());
    let writer = std::thread::spawn(move || {
        if let (Some(mut si), Some(d)) = (stdin, data) {
            let _ = si.write_all(&d);
        }
    });
    let out = child
        .wait_with_output()
        .map_err(|e| format!("git failed: {e}"))?;
    let _ = writer.join();
    Ok(Cmd {
        code: out.status.code().unwrap_or(-1),
        stdout: out.stdout,
        stderr: out.stderr,
    })
}

fn lossy(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn first12(s: &str) -> String {
    s.chars().take(12).collect()
}

type BaseFloors = (Option<String>, BTreeMap<String, i128>, Vec<String>);

fn base_floors(git_ref: &str) -> R<BaseFloors> {
    let r = git(
        &[
            "rev-parse",
            "--verify",
            "--quiet",
            &format!("{git_ref}^{{commit}}"),
        ],
        None,
    )?;
    let sha = py_strip(&lossy(&r.stdout)).to_string();
    if r.code != 0 || sha.is_empty() {
        return Ok((
            None,
            BTreeMap::new(),
            vec![format!(
                "floor-base: cannot resolve {} to a commit — the per-oracle \
                 comparison has NO reference, and a gate with no reference passes \
                 everything. Fetch the base (Claim Check uses fetch-depth: 0) or \
                 pass a resolvable --floor-base.",
                py_repr(git_ref)
            )],
        ));
    }
    let ls = git(&["ls-tree", "--name-only", &sha, "scripts/repro/"], None)?;
    if ls.code != 0 {
        return Ok((
            Some(sha.clone()),
            BTreeMap::new(),
            vec![format!(
                "floor-base: `git ls-tree` failed at {}: {}",
                first12(&sha),
                py_strip(&lossy(&ls.stderr))
            )],
        ));
    }
    let listing_text = lossy(&ls.stdout);
    let paths: Vec<&str> = py_splitlines(&listing_text)
        .into_iter()
        .filter(|p| p.matches('/').count() == 2 && (p.ends_with(".py") || p.ends_with(".sh")))
        .collect();
    let mut floors: BTreeMap<String, i128> = BTreeMap::new();
    if !paths.is_empty() {
        let req: String = paths.iter().map(|p| format!("{sha}:{p}\n")).collect();
        let cat = git(&["cat-file", "--batch"], Some(req.as_bytes()))?;
        if cat.code != 0 {
            return Ok((
                Some(sha.clone()),
                BTreeMap::new(),
                vec![format!(
                    "floor-base: `git cat-file` failed at {}",
                    first12(&sha)
                )],
            ));
        }
        let buf = &cat.stdout;
        let mut pos = 0usize;
        for p in &paths {
            let Some(rel_nl) = buf
                .get(pos..)
                .and_then(|s| s.iter().position(|b| *b == b'\n'))
            else {
                return Err("ValueError: subsection not found".into());
            };
            let nl = pos + rel_nl;
            let header_s = lossy(&buf[pos..nl]);
            let header: Vec<&str> = header_s
                .split(py_isspace)
                .filter(|x| !x.is_empty())
                .collect();
            if header.len() != 3 || header[1] != "blob" {
                return Ok((
                    Some(sha.clone()),
                    BTreeMap::new(),
                    vec![format!("floor-base: cannot read {p} at {}", first12(&sha))],
                ));
            }
            let size = py_int(header[2]).ok_or("ValueError: bad blob size")? as usize;
            let end = (nl + 1 + size).min(buf.len());
            let body = decode_ignore(&buf[nl + 1..end]);
            pos = nl + 1 + size + 1;
            if let Some(f) = emulation_floor_of(&body) {
                floors.insert(basename(p).to_string(), f);
            }
        }
    }
    if floors.is_empty() {
        return Ok((
            Some(sha.clone()),
            BTreeMap::new(),
            vec![format!(
                "floor-base: VACUOUS — the base {} has NO wired \
                 `ci-checks: emulations` oracle, so every oracle here would read as \
                 an addition and nothing could shrink. Wrong ref, or a broken read.",
                first12(&sha)
            )],
        ));
    }
    Ok((Some(sha), floors, Vec::new()))
}

struct Stats {
    compared: i128,
    raised: i128,
    waived: i128,
    added: i128,
}

fn compare_floors(
    base: &BTreeMap<String, i128>,
    head_texts: &[(String, String)],
) -> R<(Stats, Vec<String>)> {
    let mut fails: Vec<String> = Vec::new();
    let mut head_floors: BTreeMap<String, i128> = BTreeMap::new();
    let mut waivers: BTreeMap<String, Vec<(i128, i128)>> = BTreeMap::new();
    for (name, text) in head_texts {
        let f = emulation_floor_of(text);
        if let Some(f) = f {
            head_floors.insert(name.clone(), f);
        }
        let (w, wf) = parse_shrinks(text, &format!("scripts/repro/{name}"));
        fails.extend(wf);
        if !w.is_empty() {
            let cur = f.unwrap_or(0);
            for (frm, to) in &w {
                if *to != cur {
                    fails.push(format!(
                        "scripts/repro/{name}: STALE `ci-checks-shrink: \
                         emulations {frm} -> {to}` — the script now attests \
                         {cur}. A shrink waiver names one transition; once the \
                         floor moves again it authorises nothing. Delete it in \
                         this PR (or replace it, if this PR shrinks again)."
                    ));
                }
            }
            waivers.insert(name.clone(), w);
        }
    }

    let mut tombs: BTreeMap<String, Vec<(i128, i128)>> = BTreeMap::new();
    let tomb_dir_is_dir = std::fs::metadata(RETIRED_DIR)
        .map(|m| m.is_dir())
        .unwrap_or(false);
    let mut tomb_names: Vec<String> = if tomb_dir_is_dir {
        listing(RETIRED_DIR)
            .into_iter()
            .filter(|n| n.ends_with(RETIRED_SUFFIX))
            .collect()
    } else {
        Vec::new()
    };
    tomb_names.sort();
    for tname in tomb_names {
        let name = tname[..tname.len() - RETIRED_SUFFIX.len()].to_string();
        let rel = format!("{RETIRED_DIR}/{tname}");
        let (w, wf) = parse_shrinks(&read_text(&rel)?, &rel);
        let wf_empty = wf.is_empty();
        fails.extend(wf);
        if w.is_empty() && wf_empty {
            fails.push(format!(
                "{rel}: a tombstone must carry one \
                 `# ci-checks-shrink: emulations <from> -> 0 — <reason>`"
            ));
        }
        for (_, to) in &w {
            if *to != 0 {
                fails.push(format!("{rel}: a tombstone retires to 0, not {to}"));
            }
        }
        if head_texts.iter().any(|(n, _)| *n == name) {
            fails.push(format!(
                "{rel}: tombstone for scripts/repro/{name}, which EXISTS — a \
                 re-added oracle must delete its tombstone, or the old \
                 retirement stays a standing licence to delete it again."
            ));
        }
        tombs.insert(name, w);
    }

    let mut stats = Stats {
        compared: base.len() as i128,
        raised: 0,
        waived: 0,
        added: 0,
    };
    let mut unchanged = 0i128;
    for (name, b) in base {
        let b = *b;
        let h = head_floors.get(name).copied();
        if let Some(h) = h
            && h >= b
        {
            if h == b {
                unchanged += 1;
            } else {
                stats.raised += 1;
            }
            continue;
        }
        let now = h.unwrap_or(0);
        let in_head = head_texts.iter().any(|(n, _)| n == name);
        let (have, where_, what, hint): (Vec<(i128, i128)>, String, String, String);
        if in_head {
            have = waivers.get(name).cloned().unwrap_or_default();
            where_ = format!("scripts/repro/{name}");
            what = match h {
                None => "is no longer a wired `ci-checks: emulations` oracle \
                         (status flipped, or mode changed)"
                    .to_string(),
                Some(h) => format!("declares `emulations >= {h}`"),
            };
            hint = format!(
                "add `# ci-checks-shrink: emulations {b} -> {now} — \
                 <reason>` to its header"
            );
        } else {
            have = tombs.get(name).cloned().unwrap_or_default();
            where_ = format!("scripts/repro/{name}");
            what = "is GONE (deleted or renamed)".to_string();
            hint = format!(
                "add {RETIRED_DIR}/{name}{RETIRED_SUFFIX} carrying \
                 `# ci-checks-shrink: emulations {b} -> 0 — <reason>`"
            );
        }
        if have.iter().any(|(frm, to)| *frm == b && *to == now) {
            stats.waived += 1;
            continue;
        }
        fails.push(format!(
            "{where_}: emulation floor SHRANK against the base — it was a wired \
             `emulations >= {b}` oracle there and {what}. That is the failure \
             #910 exists to catch: an oracle that lost execution. If the loss is \
             genuine and justified, {hint}; never lower a floor to green a build."
        ));
    }
    let _ = unchanged;
    stats.added = head_floors
        .keys()
        .filter(|n| !base.contains_key(*n))
        .count() as i128;
    Ok((stats, fails))
}

type Summary = BTreeMap<String, J>;

fn int_of(s: &Summary, k: &str) -> i128 {
    match s.get(k) {
        Some(J::Int(i)) => *i,
        _ => 0,
    }
}

/// Per-mode floor ledger: mode -> (scripts, floor).
fn modes_of(recs: &[Rec]) -> BTreeMap<String, (i128, i128)> {
    let mut modes: BTreeMap<String, (i128, i128)> = BTreeMap::new();
    for r in recs {
        if r.status != "wired" {
            continue;
        }
        if let Some((m, f)) = &r.checks {
            let e = modes.entry(m.clone()).or_insert((0, 0));
            e.0 += 1;
            e.1 = e.1.saturating_add(*f);
        }
    }
    modes
}

fn summarize(records: &[Rec]) -> Summary {
    let mut out: Summary = BTreeMap::new();
    out.insert("total".into(), J::Int(records.len() as i128));
    for k in ["wired", "manual", "unwired", "undeclared"] {
        out.insert(k.into(), J::Int(0));
    }
    let mut by_cat: BTreeMap<String, J> = BTreeMap::new();
    for r in records {
        let e = out.entry(r.status.clone()).or_insert(J::Int(0));
        if let J::Int(i) = e {
            *i += 1;
        }
        if r.status == "manual"
            && let Some(c) = &r.category
        {
            let e = by_cat.entry(c.clone()).or_insert(J::Int(0));
            if let J::Int(i) = e {
                *i += 1;
            }
        }
    }
    out.insert("manual_by_category".into(), J::Obj(by_cat));
    out.insert(
        "wired_unreferenced".into(),
        J::Int(
            records
                .iter()
                .filter(|r| r.status == "wired" && r.workflows.is_empty())
                .count() as i128,
        ),
    );
    let modes = modes_of(records);
    let mut mj: BTreeMap<String, J> = BTreeMap::new();
    for (m, (n, f)) in &modes {
        let mut e = BTreeMap::new();
        e.insert("scripts".into(), J::Int(*n));
        e.insert("floor".into(), J::Int(*f));
        mj.insert(m.clone(), J::Obj(e));
    }
    out.insert("checks_by_mode".into(), J::Obj(mj));
    out.insert(
        "checks_undeclared".into(),
        J::Int(
            records
                .iter()
                .filter(|r| r.status == "wired" && r.checks.is_none())
                .count() as i128,
        ),
    );
    out.insert(
        "emulation_floor".into(),
        J::Int(modes.get("emulations").map_or(0, |e| e.1)),
    );
    out
}

// ---------------------------------------------------------------------------
// argparse (the subset the Python declares)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Args {
    json: Option<String>,
    list: bool,
    min_emulation_floor: Option<i128>,
    floor_base: Option<String>,
}

enum Parsed {
    Run(Args),
    Help,
    Usage(String),
}

const LONGS: [&str; 5] = [
    "--help",
    "--json",
    "--list",
    "--min-emulation-floor",
    "--floor-base",
];

fn resolve_long(opt: &str) -> Result<Option<&'static str>, String> {
    if let Some(e) = LONGS.iter().find(|l| **l == opt) {
        return Ok(Some(e));
    }
    let m: Vec<&&str> = LONGS.iter().filter(|l| l.starts_with(opt)).collect();
    match m.len() {
        0 => Ok(None),
        1 => Ok(Some(m[0])),
        _ => Err(format!(
            "ambiguous option: {opt} could match {}",
            m.iter().map(|s| **s).collect::<Vec<_>>().join(", ")
        )),
    }
}

fn is_negative_number(a: &str) -> bool {
    static NEG: OnceLock<Regex> = OnceLock::new();
    NEG.get_or_init(|| rx(r"^-\d+$|^-\d*\.\d+$")).is_match(a)
}

/// argparse's classification of an argument string as an option ('O').
fn looks_like_option(a: &str) -> bool {
    if !a.starts_with('-') || a == "-" {
        return false;
    }
    if a == "-h" || a == "--" {
        return true;
    }
    if a.starts_with("--") {
        let key = a.split_once('=').map_or(a, |(k, _)| k);
        if !matches!(resolve_long(key), Ok(None)) {
            return true;
        }
    }
    !(is_negative_number(a) || a.contains(' '))
}

fn parse_args(argv: &[String]) -> Parsed {
    let mut a = Args::default();
    let mut extras: Vec<String> = Vec::new();
    let mut i = 0;
    while i < argv.len() {
        let arg = &argv[i];
        i += 1;
        if arg == "-h" {
            return Parsed::Help;
        }
        if arg == "--" {
            extras.extend(argv[i..].iter().cloned());
            break;
        }
        if !arg.starts_with("--") {
            extras.push(arg.clone());
            continue;
        }
        let (key, explicit) = match arg.split_once('=') {
            Some((k, v)) => (k, Some(v.to_string())),
            None => (arg.as_str(), None),
        };
        let opt = match resolve_long(key) {
            Ok(Some(o)) => o,
            Ok(None) => {
                extras.push(arg.clone());
                continue;
            }
            Err(e) => return Parsed::Usage(e),
        };
        match opt {
            "--help" => {
                if explicit.is_some() {
                    return Parsed::Usage(format!(
                        "argument -h/--help: ignored explicit argument {}",
                        py_repr(explicit.as_deref().unwrap_or(""))
                    ));
                }
                return Parsed::Help;
            }
            "--list" => {
                if let Some(v) = explicit {
                    return Parsed::Usage(format!(
                        "argument --list: ignored explicit argument {}",
                        py_repr(&v)
                    ));
                }
                a.list = true;
            }
            _ => {
                let val = match explicit {
                    Some(v) => v,
                    None => {
                        if i < argv.len() && !looks_like_option(&argv[i]) {
                            i += 1;
                            argv[i - 1].clone()
                        } else {
                            return Parsed::Usage(format!("argument {opt}: expected one argument"));
                        }
                    }
                };
                match opt {
                    "--json" => a.json = Some(val),
                    "--floor-base" => a.floor_base = Some(val),
                    _ => match py_int(&val) {
                        Some(n) => a.min_emulation_floor = Some(n),
                        None => {
                            return Parsed::Usage(format!(
                                "argument --min-emulation-floor: invalid int value: {}",
                                py_repr(&val)
                            ));
                        }
                    },
                }
            }
        }
    }
    if !extras.is_empty() {
        return Parsed::Usage(format!("unrecognized arguments: {}", extras.join(" ")));
    }
    Parsed::Run(a)
}

const HELP: &str = "usage: oracle-wiring-check [-h] [--json PATH] [--list]
                          [--min-emulation-floor N] [--floor-base REF]

oracle_wiring_check — gate the EXECUTION-ORACLE surface against CI wiring.

options:
  -h, --help            show this help message and exit
  --json PATH           write the summary as JSON
  --list                print every script + status
  --min-emulation-floor N
                        fail if the summed `ci-checks: emulations` floors drop
                        below N (the #910 ratchet; direction is UP)
  --floor-base REF      RQ-91-EMUFLOOR: compare EACH wired oracle's `ci-checks:
                        emulations` floor against the tree at REF (the commit
                        this change lands on); a lowered floor, a flipped
                        status, a changed mode or a deleted oracle is red
                        unless waived where it happens. Replaces the summed
                        `--exact-emulation-floor` pin every oracle PR
                        conflicted on.
";

// ---------------------------------------------------------------------------
// main
// ---------------------------------------------------------------------------

fn emit(out: &mut String, s: &str) {
    out.push_str(s);
    out.push('\n');
}

/// Pad to `w` CODE POINTS on the right (`{x:<w}`).
fn padr(s: &str, w: usize) -> String {
    let n = plen(s);
    format!("{s}{}", " ".repeat(w.saturating_sub(n)))
}

fn run(args: &Args, out: &mut String) -> R<i32> {
    let scripts = glob_sorted("scripts/repro", &[".py", ".sh"]);
    let mut workflows = glob_sorted(".github/workflows", &[".yml"]);
    workflows.extend(glob_sorted(".github/workflows", &[".yaml"]));
    workflows.sort();

    if scripts.is_empty() {
        return Err("oracle_wiring_check: VACUOUS — scripts/repro/*.py matched NO files".into());
    }
    if workflows.is_empty() {
        return Err(
            "oracle_wiring_check: VACUOUS — .github/workflows/*.yml matched NO files".into(),
        );
    }

    let (records, mut fails) = classify(&scripts, &workflows)?;
    let mut summary = summarize(&records);

    if int_of(&summary, "wired") == 0 {
        fails.push(
            "VACUOUS — zero scripts classify as `wired`; the reference \
             derivation is broken (did the workflow layout move?)"
                .into(),
        );
    }
    if int_of(&summary, "emulation_floor") == 0 {
        fails.push(
            "VACUOUS — no `wired` oracle declares `ci-checks: emulations`; the \
             execution population is unmeasured."
                .into(),
        );
    }
    if let Some(git_ref) = &args.floor_base {
        let (sha, base, bfails) = base_floors(git_ref)?;
        let ok = bfails.is_empty();
        fails.extend(bfails);
        if ok {
            let mut head_texts: Vec<(String, String)> = Vec::new();
            for s in &scripts {
                head_texts.push((basename(s).to_string(), read_text(s)?));
            }
            let (stats, cfails) = compare_floors(&base, &head_texts)?;
            fails.extend(cfails);
            summary.insert("floor_base".into(), J::Str(sha.unwrap_or_default()));
            summary.insert("floor_base_compared".into(), J::Int(stats.compared));
            summary.insert("floor_base_raised".into(), J::Int(stats.raised));
            summary.insert("floor_base_waived".into(), J::Int(stats.waived));
            summary.insert("floor_base_added".into(), J::Int(stats.added));
        } else {
            summary.insert("floor_base_compared".into(), J::Int(0));
        }
    }
    if let Some(min) = args.min_emulation_floor
        && int_of(&summary, "emulation_floor") < min
    {
        fails.push(format!(
            "check-floor RATCHET BROKEN: summed `ci-checks: emulations` \
             floors {} < recorded minimum \
             {min}. An oracle lost execution, or a \
             floor was lowered. Lower the ledger only when the evidence \
             genuinely weakened — never to green a build.",
            int_of(&summary, "emulation_floor")
        ));
    }

    if args.list {
        let mut sorted: Vec<&Rec> = records.iter().collect();
        sorted.sort_by(|a, b| (&a.status, &a.script).cmp(&(&b.status, &b.script)));
        for r in sorted {
            let tag = match &r.category {
                Some(c) => format!("{}({c})", r.status),
                None => r.status.clone(),
            };
            let where_ = if r.workflows.is_empty() {
                "-".to_string()
            } else {
                r.workflows.join(",")
            };
            emit(
                out,
                &format!(
                    "  {} {} {where_}",
                    padr(&tag, 22),
                    padr(basename(&r.script), 52)
                ),
            );
        }
        emit(out, "");
    }

    emit(
        out,
        &format!(
            "oracle wiring: {} repro scripts — {} wired, {} manual, {} unwired(debt), {} UNDECLARED",
            int_of(&summary, "total"),
            int_of(&summary, "wired"),
            int_of(&summary, "manual"),
            int_of(&summary, "unwired"),
            int_of(&summary, "undeclared")
        ),
    );
    if let Some(J::Obj(m)) = summary.get("manual_by_category")
        && !m.is_empty()
    {
        let parts: Vec<String> = m
            .iter()
            .map(|(k, v)| format!("{k}={}", if let J::Int(i) = v { *i } else { 0 }))
            .collect();
        emit(out, &format!("  manual by category: {}", parts.join(", ")));
    }
    let modes = modes_of(&records);
    for (mode, (n, f)) in &modes {
        emit(
            out,
            &format!(
                "  ci-checks {} {n:>4} scripts, floor total {f}",
                padr(mode, 11)
            ),
        );
    }
    if int_of(&summary, "checks_undeclared") != 0 {
        emit(
            out,
            &format!(
                "  ci-checks UNDECLARED: {}",
                int_of(&summary, "checks_undeclared")
            ),
        );
    }
    if let Some(J::Str(fb)) = summary.get("floor_base")
        && !fb.is_empty()
    {
        emit(
            out,
            &format!(
                "  floor-base {}: compared {} base emulations oracles — {} raised, {} waived shrink(s), {} new",
                first12(fb),
                int_of(&summary, "floor_base_compared"),
                int_of(&summary, "floor_base_raised"),
                int_of(&summary, "floor_base_waived"),
                int_of(&summary, "floor_base_added")
            ),
        );
    }

    summary.insert("failures".into(), J::Int(fails.len() as i128));

    if let Some(path) = args.json.as_deref().filter(|p| !p.is_empty()) {
        let mut top = BTreeMap::new();
        top.insert("summary".to_string(), J::Obj(summary.clone()));
        top.insert(
            "scripts".to_string(),
            J::List(records.iter().map(Rec::to_j).collect()),
        );
        let text = format!("{}\n", dumps(&J::Obj(top)));
        std::fs::write(path, text).map_err(|e| format!("cannot write {path}: {e}"))?;
    }

    if let Ok(step_summary) = std::env::var("GITHUB_STEP_SUMMARY")
        && !step_summary.is_empty()
    {
        let mut s = String::new();
        s.push_str("### Oracle wiring (#890)\n\n");
        s.push_str(&format!(
            "| total | wired | manual | unwired (debt) | undeclared |\n\
             |---|---|---|---|---|\n\
             | {} | {} | {} \
             | {} | {} |\n\n",
            int_of(&summary, "total"),
            int_of(&summary, "wired"),
            int_of(&summary, "manual"),
            int_of(&summary, "unwired"),
            int_of(&summary, "undeclared")
        ));
        let mut debt: Vec<&Rec> = records.iter().filter(|r| r.status == "unwired").collect();
        if !debt.is_empty() {
            s.push_str("**Unwired debt** (wire these; the count must ratchet down):\n\n");
            debt.sort_by(|a, b| a.script.cmp(&b.script));
            for r in debt {
                s.push_str(&format!("- `{}` — {}\n", basename(&r.script), r.reason));
            }
            s.push('\n');
        }
        s.push_str("### Oracle check floors (#910)\n\n");
        s.push_str(
            "What each wired oracle ASSERTS beyond exit 0, enforced per run \
             by `scripts/oracle_run.py`. Reported per mode and **not summed \
             across modes** — emulator entries, compilations and printed \
             counts are three different units.\n\n",
        );
        s.push_str("| mode | oracles | floor total |\n|---|---|---|\n");
        for (mode, (n, f)) in &modes {
            s.push_str(&format!("| `{mode}` | {n} | {f} |\n"));
        }
        s.push_str(
            "\nThis is a separate population from the \
             `Rust-test Line Coverage` percentage, which cannot see any of \
             it (the oracles run the compiler as an uninstrumented \
             subprocess, from other jobs). Do not add them together.\n\n",
        );
        let mut fh = std::fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(&step_summary)
            .map_err(|e| format!("cannot open {step_summary}: {e}"))?;
        fh.write_all(s.as_bytes())
            .map_err(|e| format!("cannot write {step_summary}: {e}"))?;
    }

    if !fails.is_empty() {
        emit(out, "");
        for f in &fails {
            emit(out, &format!("FAIL {f}"));
        }
        emit(out, &format!("\n{} oracle-wiring failure(s).", fails.len()));
        return Ok(1);
    }
    emit(
        out,
        "all repro scripts declare a CI status, and every `wired` one is wired.",
    );
    Ok(0)
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let args = match parse_args(&argv) {
        Parsed::Run(a) => a,
        Parsed::Help => {
            print!("{HELP}");
            return;
        }
        Parsed::Usage(m) => {
            eprintln!(
                "usage: oracle-wiring-check [-h] [--json PATH] [--list] \
                 [--min-emulation-floor N] [--floor-base REF]\n\
                 oracle-wiring-check: error: {m}"
            );
            std::process::exit(2);
        }
    };
    let mut out = String::new();
    let result = run(&args, &mut out);
    {
        let stdout = std::io::stdout();
        let mut lock = stdout.lock();
        let _ = lock.write_all(out.as_bytes());
        let _ = lock.flush();
    }
    match result {
        Ok(code) => std::process::exit(code),
        Err(m) => {
            eprintln!("{m}");
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repr_quotes_and_escapes() {
        assert_eq!(py_repr("abc"), "'abc'");
        assert_eq!(py_repr("it's"), "\"it's\"");
        assert_eq!(py_repr("a\"b'c"), "'a\"b\\'c'");
        assert_eq!(py_repr("a\\b\n\r\t"), "'a\\\\b\\n\\r\\t'");
        assert_eq!(py_repr("\x00\x1f\x7f"), "'\\x00\\x1f\\x7f'");
        assert_eq!(py_repr("—é"), "'—é'");
        assert_eq!(py_repr("\u{85}\u{a0}\u{200b}"), "'\\x85\\xa0\\u200b'");
        assert_eq!(py_repr("\u{10ffff}\u{e000}"), "'\\U0010ffff\\ue000'");
        assert_eq!(py_repr("\u{378}"), "'\\u0378'");
        assert_eq!(py_repr("\u{1f600}"), "'\u{1f600}'");
    }

    #[test]
    fn dumps_matches_python() {
        let mut m = BTreeMap::new();
        m.insert("b".to_string(), J::List(vec![]));
        m.insert("a".to_string(), J::Obj(BTreeMap::new()));
        m.insert(
            "c".to_string(),
            J::List(vec![
                J::Int(1),
                J::Null,
                J::Str("é\u{1f600}\"\\\n\x01\x7f".into()),
            ]),
        );
        let mut inner = BTreeMap::new();
        inner.insert("z".to_string(), J::Int(-3));
        inner.insert("y".to_string(), J::Str("x".into()));
        m.insert("d".to_string(), J::Obj(inner));
        let want = "{\n  \"a\": {},\n  \"b\": [],\n  \"c\": [\n    1,\n    null,\n    \
                    \"\\u00e9\\ud83d\\ude00\\\"\\\\\\n\\u0001\\u007f\"\n  ],\n  \"d\": {\n    \"y\": \"x\",\n    \"z\": -3\n  }\n}";
        assert_eq!(dumps(&J::Obj(m)), want);
    }

    #[test]
    fn splitlines_matches_python() {
        assert_eq!(py_splitlines("a\nb"), vec!["a", "b"]);
        assert_eq!(py_splitlines("a\n"), vec!["a"]);
        assert_eq!(py_splitlines("a\r\nb\rc"), vec!["a", "b", "c"]);
        assert_eq!(py_splitlines("\n\n"), vec!["", ""]);
        assert_eq!(py_splitlines(""), Vec::<&str>::new());
        assert_eq!(
            py_splitlines("a\x0bb\x0cc\x1cd\x1de\x1ef\u{85}g\u{2028}h\u{2029}i"),
            vec!["a", "b", "c", "d", "e", "f", "g", "h", "i"]
        );
        assert_eq!(py_splitlines("a\n\rb"), vec!["a", "", "b"]);
    }

    #[test]
    fn strip_matches_python() {
        assert_eq!(py_strip(" \x1c\x1fa b\u{85}\u{a0}\u{3000}\t\n"), "a b");
        assert_eq!(py_strip("\u{200b}x"), "\u{200b}x");
        assert_eq!(py_strip(""), "");
        assert_eq!(
            py_strip("-—: x".trim_start_matches(['-', '—', ':', ' '])),
            "x"
        );
    }

    #[test]
    fn str_of_values() {
        assert_eq!(py_str(&V::Str("s".into())), "s");
        assert_eq!(py_str(&V::Bool(true)), "True");
        assert_eq!(py_str(&V::Bool(false)), "False");
        assert_eq!(py_str(&V::Null), "None");
        assert_eq!(py_str(&V::Int("12".into())), "12");
        let v = parse_json(r#"{"k":"v","n":[1,"a",null,true,1.5,{"x":"it's"}],"e":{},"l":[]}"#)
            .unwrap();
        assert_eq!(
            py_str(&v),
            "{'k': 'v', 'n': [1, 'a', None, True, 1.5, {'x': \"it's\"}], 'e': {}, 'l': []}"
        );
    }

    #[test]
    fn float_repr() {
        for (j, want) in [
            ("1.0", "1.0"),
            ("1e16", "1e+16"),
            ("1e15", "1000000000000000.0"),
            ("0.0001", "0.0001"),
            ("0.00001", "1e-05"),
            ("1.5e300", "1.5e+300"),
            ("-2.5", "-2.5"),
            ("123456789.125", "123456789.125"),
            ("1e22", "1e+22"),
            ("0.1", "0.1"),
            ("5e-324", "5e-324"),
        ] {
            assert_eq!(py_str(&parse_json(j).unwrap()), want, "{j}");
        }
        assert_eq!(py_float_repr(-0.0), "-0.0");
    }

    #[test]
    fn py_int_forms() {
        assert_eq!(py_int(" +12 "), Some(12));
        assert_eq!(py_int("-1_000"), Some(-1000));
        assert_eq!(py_int("1__0"), None);
        assert_eq!(py_int("_1"), None);
        assert_eq!(py_int("1_"), None);
        assert_eq!(py_int(""), None);
        assert_eq!(py_int("-"), None);
        assert_eq!(py_int("\u{663}\u{661}"), Some(31));
        assert_eq!(py_int("\u{1d7d9}"), Some(1));
        assert_eq!(py_int("1.0"), None);
    }

    #[test]
    fn decode_and_newlines() {
        assert_eq!(decode_ignore(b"a\xffb\xe2\x82c"), "abc");
        assert_eq!(universal_newlines("a\r\nb\rc\n"), "a\nb\nc\n");
    }

    #[test]
    fn echo_and_argparse() {
        assert!(pure_echo("  echo hi"));
        assert!(pure_echo("echo"));
        assert!(!pure_echo("echoes"));
        assert!(!pure_echo("x echo"));
        let a = |v: &[&str]| parse_args(&v.iter().map(|s| s.to_string()).collect::<Vec<_>>());
        assert!(matches!(a(&["--min", "-5"]), Parsed::Run(x) if x.min_emulation_floor == Some(-5)));
        assert!(matches!(a(&["--l"]), Parsed::Run(x) if x.list));
        assert!(matches!(a(&["--json=-x"]), Parsed::Run(x) if x.json.as_deref() == Some("-x")));
        assert!(matches!(a(&["--json"]), Parsed::Usage(_)));
        assert!(matches!(a(&["--bogus"]), Parsed::Usage(_)));
        assert!(matches!(
            a(&["--min-emulation-floor", "x"]),
            Parsed::Usage(_)
        ));
        assert!(matches!(a(&["-h"]), Parsed::Help));
    }

    #[test]
    fn status_regex_matches_python_shape() {
        let t = "# ci-status: manual (hardware) — needs a real board\n";
        let c = res().status.captures(t).unwrap();
        assert_eq!(&c["status"], "manual");
        assert_eq!(&c["category"], "hardware");
        assert_eq!(&c["reason"], "needs a real board");
    }
}
