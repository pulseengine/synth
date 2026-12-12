// rivet: verifies RQ-92-DOCRULES
//! `lever-docs`: checks that every `SYNTH_*` environment variable ("lever")
//! the compiler's non-test code mentions is documented in `docs/levers.md`,
//! and that every documented lever still exists in the source.
//!
//! # How the population is derived (and its limits)
//!
//! A census is bounded by its pattern's spellings, so this does NOT look for
//! `env::var("NAME")` call shapes. The tree spells an env read at least as
//! `std::env::var("X")`, `std::env::var_os("X")`, a `pub const NAME: &str =
//! "X"` later passed to `env::var`, and a bare `"SYNTH_"` prefix scan
//! (`env::vars().filter(starts_with)`); a helper that wraps a read and takes
//! the name as an argument would be a fifth. Instead:
//!
//! * every file `crates/*/src/**/*.rs` and `crates/*/build.rs` is scanned
//!   (directories named `tests` are skipped);
//! * ANY token `SYNTH_[A-Z0-9_]*[A-Z0-9]` on a non-comment, non-test line is a
//!   lever CANDIDATE, whatever call it appears in (literal, const, message
//!   text, `format!` argument);
//! * each candidate must be documented in `docs/levers.md` OR be listed in
//!   [`NOT_A_LEVER`] with a reason. Nothing is dropped silently.
//!
//! This errs toward counting: a name that only appears inside a message
//! string is still a candidate. What it cannot see: a name assembled at run
//! time (`format!("SYNTH_{x}")`), which has no literal to find. The bare
//! prefix `"SYNTH_"` (a prefix scan, which reads every `SYNTH_*` variable
//! generically) is not a name; it is counted and printed as a `note:` line so
//! the doc's prose about it can be kept honest, and is not itself gated.
//!
//! The checker's own source file is skipped (its allowlist and messages name
//! levers as data); it reads no environment variable.
//!
//! # What is "test code"
//!
//! A line is test code only inside a `#[cfg(test)]` module spelled exactly as
//! the repository's convention: the line `#[cfg(test)]` immediately followed
//! by a line starting `mod tests`. The region runs from there until the next
//! line that starts in column 0 with something other than `}`, whitespace or
//! blank (i.e. the next top-level item), so a test module that is not at the
//! end of its file does not hide the code after it. Any other `#[cfg(test)]`
//! item (a `#[cfg(test)] fn`, a differently named module) is treated as NON-
//! test: when unsure the code counts, so its lever must be documented. A
//! full-line `//` comment is not code and is skipped; block comments are not
//! parsed (their text counts, conservatively).
//!
//! # The documented-entry syntax
//!
//! An entry is a Markdown heading (2 to 4 `#`) whose text starts with the
//! backticked name: ``### `SYNTH_NAME` ``. A mention in prose, in a table
//! cell or inside another lever's section does not count. The page's
//! inventory table (a row starting ``| `SYNTH_NAME` ``) must list exactly
//! the same names as the entries; a mismatch either way is a finding.
//!
//! Usage: `lever-docs [--root <dir>] [--list]`, default root `.` (the repo
//! root). `--list` prints the derived lever names, one per line, and exits 0
//! (use it to regenerate the inventory table). Exit 0 = clean; 1 = findings
//! (one `lever-docs: REFUSED ...` line each); 2 = usage or I/O error, or an
//! empty derived population (a scan that found nothing proves nothing).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::exit;

/// Candidates that are NOT levers (nothing reads them as environment
/// variables). `(name, reason)`. A name here is exempt from "undocumented";
/// it is also a STALE doc entry if `docs/levers.md` documents it.
const NOT_A_LEVER: &[(&str, &str)] = &[(
    // sel_dsl/mod.rs: the name sits in the text of the generated Rocq file's
    // header comment (non-test code). The only READ of it is inside that
    // file's `#[cfg(test)] mod tests` (the regeneration test), so the compiler
    // never reads it. docs/levers.md says so in prose.
    "SYNTH_SEL_DSL_REGEN",
    "named only in generated-Rocq header text; read solely by a test",
)];

const PREFIX: &str = concat!("SYNTH", "_");

/// The region of `text` that is non-test code, as `(1-based line number, line)`.
fn non_test_lines(text: &str) -> Vec<(usize, &str)> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut in_test = false;
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i];
        if in_test {
            // The test module ends at the next column-0 line that is not a
            // closing brace or blank.
            let col0_item = l
                .chars()
                .next()
                .is_some_and(|c| !c.is_whitespace() && c != '}');
            if !col0_item {
                i += 1;
                continue;
            }
            in_test = false;
        }
        if l.trim_end() == "#[cfg(test)]"
            && lines
                .get(i + 1)
                .is_some_and(|n| n.trim_start().starts_with("mod tests"))
        {
            in_test = true;
            i += 2;
            continue;
        }
        out.push((i + 1, l));
        i += 1;
    }
    out
}

/// Every `SYNTH_...` token on a line: `(name, is_exact_string_literal)`.
/// The bare prefix (no name characters after it) is returned as `("SYNTH_", _)`.
fn tokens(line: &str) -> Vec<(String, bool)> {
    let b = line.as_bytes();
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(off) = line[from..].find(PREFIX) {
        let s = from + off;
        let mut e = s + PREFIX.len();
        from = e;
        // Not the tail of a longer identifier (`MY_SYNTH_X`, `xSYNTH_X`).
        if s > 0 && (b[s - 1].is_ascii_alphanumeric() || b[s - 1] == b'_') {
            continue;
        }
        while e < b.len() && (b[e].is_ascii_uppercase() || b[e].is_ascii_digit() || b[e] == b'_') {
            e += 1;
        }
        let mut name_end = e;
        while name_end > s + PREFIX.len() && b[name_end - 1] == b'_' {
            name_end -= 1;
        }
        let exact = s > 0 && b[s - 1] == b'"' && b.get(e) == Some(&b'"');
        if name_end == s + PREFIX.len() {
            out.push((PREFIX.to_string(), exact));
        } else {
            out.push((line[s..name_end].to_string(), exact));
        }
        from = e.max(from);
    }
    out
}

#[derive(Debug, Default, PartialEq)]
struct Scan {
    /// name -> first site (`path:line`), exact-literal sites counted apart.
    names: BTreeMap<String, String>,
    /// names seen as an exact `"SYNTH_X"` literal (the strong signal).
    literal: BTreeSet<String>,
    /// sites of the bare `"SYNTH_"` prefix.
    prefix_sites: Vec<String>,
}

fn scan_text(path: &str, text: &str, scan: &mut Scan) {
    for (n, l) in non_test_lines(text) {
        if l.trim_start().starts_with("//") {
            continue;
        }
        for (name, exact) in tokens(l) {
            let site = format!("{path}:{n}");
            if name == PREFIX {
                scan.prefix_sites.push(site);
                continue;
            }
            if exact {
                scan.literal.insert(name.clone());
            }
            scan.names.entry(name).or_insert(site);
        }
    }
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let mut entries: Vec<_> = std::fs::read_dir(dir)?.collect::<Result<_, _>>()?;
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let p = e.path();
        let ty = e.file_type()?;
        if ty.is_dir() {
            if e.file_name() != "tests" {
                rs_files(&p, out)?;
            }
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
    Ok(())
}

fn scan_root(root: &Path) -> Result<Scan, String> {
    let crates = root.join("crates");
    let mut dirs: Vec<_> = std::fs::read_dir(&crates)
        .map_err(|e| format!("cannot read {}: {e}", crates.display()))?
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    let mut scan = Scan::default();
    for d in dirs {
        let mut files = Vec::new();
        let src = d.join("src");
        if src.is_dir() {
            rs_files(&src, &mut files).map_err(|e| format!("{}: {e}", src.display()))?;
        }
        let build = d.join("build.rs");
        if build.is_file() {
            files.push(build);
        }
        for f in files {
            let text = std::fs::read_to_string(&f)
                .map_err(|e| format!("cannot read {}: {e}", f.display()))?;
            let rel = f.strip_prefix(root).unwrap_or(&f).display().to_string();
            // This file's own names are data (the allowlist, messages), not reads.
            if rel.ends_with("synth-oracle/src/bin/lever-docs.rs") {
                continue;
            }
            scan_text(&rel, &text, &mut scan);
        }
    }
    Ok(scan)
}

/// Names of entries (headings) and of inventory-table rows in the doc.
fn doc_names(text: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut entries = BTreeSet::new();
    let mut rows = BTreeSet::new();
    for l in text.lines() {
        let heading = l.trim_start_matches('#');
        let hashes = l.len() - heading.len();
        let body = if (2..=4).contains(&hashes) && heading.starts_with(' ') {
            heading.trim_start().strip_prefix('`')
        } else {
            None
        };
        let row = l.strip_prefix("| `");
        for (src, dst) in [(body, &mut entries), (row, &mut rows)] {
            if let Some(rest) = src
                && let Some(end) = rest.find('`')
                && rest[..end].starts_with(PREFIX)
            {
                dst.insert(rest[..end].to_string());
            }
        }
    }
    (entries, rows)
}

#[derive(Debug, PartialEq)]
struct Verdict {
    levers: usize,
    documented: usize,
    findings: Vec<String>,
}

fn judge(scan: &Scan, doc: &str) -> Verdict {
    let allow: BTreeMap<&str, &str> = NOT_A_LEVER.iter().copied().collect();
    let derived: BTreeMap<&String, &String> = scan
        .names
        .iter()
        .filter(|(n, _)| !allow.contains_key(n.as_str()))
        .collect();
    let (entries, rows) = doc_names(doc);
    let mut findings = Vec::new();
    let mut documented = 0;
    for (n, site) in &derived {
        if entries.contains(n.as_str()) {
            documented += 1;
        } else {
            findings.push(format!(
                "{n} is read in non-test code ({site}) but has no `### `{n}`` entry in docs/levers.md (undocumented)"
            ));
        }
    }
    for e in &entries {
        if !derived.keys().any(|n| n.as_str() == e) {
            findings.push(format!(
                "docs/levers.md documents {e} but no non-test code mentions it (stale)"
            ));
        }
    }
    for e in entries.difference(&rows) {
        findings.push(format!(
            "{e} has an entry but no inventory-table row in docs/levers.md (stale)"
        ));
    }
    for r in rows.difference(&entries) {
        findings.push(format!(
            "{r} has an inventory-table row but no entry in docs/levers.md (stale)"
        ));
    }
    Verdict {
        levers: derived.len(),
        documented,
        findings,
    }
}

fn main() {
    let mut root = PathBuf::from(".");
    let mut list = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--root" => match args.next() {
                Some(d) => root = PathBuf::from(d),
                None => usage(),
            },
            "--list" => list = true,
            _ => usage(),
        }
    }
    let scan = match scan_root(&root) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("lever-docs: {e}");
            exit(2);
        }
    };
    if scan.names.is_empty() {
        eprintln!(
            "lever-docs: no SYNTH-prefixed candidate found under {}/crates; an empty population proves nothing",
            root.display()
        );
        exit(2);
    }
    if list {
        for n in scan.names.keys() {
            if !NOT_A_LEVER.iter().any(|(a, _)| a == n) {
                println!("{n}");
            }
        }
        return;
    }
    let doc_path = root.join("docs/levers.md");
    let doc = match std::fs::read_to_string(&doc_path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("lever-docs: cannot read {}: {e}", doc_path.display());
            exit(2);
        }
    };
    let allowed = scan
        .names
        .keys()
        .filter(|n| NOT_A_LEVER.iter().any(|(a, _)| a == n))
        .count();
    println!(
        "lever-docs: {} candidate name(s) found, {} of them exact string literals, {} allowlisted as not a lever",
        scan.names.len(),
        scan.literal.len(),
        allowed
    );
    for s in &scan.prefix_sites {
        println!(
            "lever-docs: note: bare {PREFIX} prefix scan at {s} (reads every variable with that prefix generically)"
        );
    }
    let v = judge(&scan, &doc);
    for f in &v.findings {
        println!("lever-docs: REFUSED {f}");
    }
    if !v.findings.is_empty() {
        println!("lever-docs: {} problem(s)", v.findings.len());
        exit(1);
    }
    println!(
        "lever-docs: {} lever(s) read in non-test code, {} documented, 0 undocumented, 0 stale",
        v.levers, v.documented
    );
}

fn usage() -> ! {
    eprintln!("usage: lever-docs [--root <dir>] [--list]");
    exit(2);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scan_of(src: &str) -> Scan {
        let mut s = Scan::default();
        scan_text("x.rs", src, &mut s);
        s
    }

    fn names(s: &Scan) -> Vec<&str> {
        s.names.keys().map(String::as_str).collect()
    }

    #[test]
    fn test_module_is_excluded_but_other_cfg_test_items_are_not() {
        let src = "fn a() { env::var(\"SYNTH_LIVE\"); }\n\
                   #[cfg(test)]\n\
                   mod tests {\n    fn t() { env::var(\"SYNTH_TESTONLY\"); }\n}\n\
                   fn after() { env::var(\"SYNTH_AFTER_TESTS\"); }\n\
                   #[cfg(test)]\n\
                   fn helper() { env::var(\"SYNTH_CFG_TEST_FN\"); }\n\
                   #[cfg(test)]\n\
                   mod other_tests {\n    fn t() { env::var(\"SYNTH_OTHER_MOD\"); }\n}\n";
        let s = scan_of(src);
        // The code after the test module counts; unsure `cfg(test)` items count.
        assert_eq!(
            names(&s),
            [
                "SYNTH_AFTER_TESTS",
                "SYNTH_CFG_TEST_FN",
                "SYNTH_LIVE",
                "SYNTH_OTHER_MOD"
            ]
        );
    }

    #[test]
    fn comments_are_skipped_and_spellings_are_all_counted() {
        let src = "// SYNTH_IN_COMMENT\n\
                   const A: &str = \"SYNTH_VIA_CONST\";\n\
                   let x = std::env::var_os(\"SYNTH_VAR_OS\");\n\
                   let m = format!(\"SYNTH_IN_MESSAGE={t} failed\");\n\
                   let p = k.starts_with(\"SYNTH_\");\n\
                   let q = MY_SYNTH_NOT_A_NAME;\n";
        let s = scan_of(src);
        assert_eq!(
            names(&s),
            ["SYNTH_IN_MESSAGE", "SYNTH_VAR_OS", "SYNTH_VIA_CONST"]
        );
        // Only the exact string literals are the strong signal.
        assert!(s.literal.contains("SYNTH_VAR_OS"));
        assert!(!s.literal.contains("SYNTH_IN_MESSAGE"));
        assert_eq!(s.prefix_sites, ["x.rs:5"]);
    }

    #[test]
    fn entry_syntax_is_a_backticked_heading_not_prose() {
        let doc = "# Levers\n\n| `SYNTH_A` | x |\n\n### `SYNTH_A`\n\nSee also `SYNTH_B` and SYNTH_C.\n\
                   ## Section mentioning `SYNTH_D` later\n#### `SYNTH_E` - tail\n# `SYNTH_F`\n";
        let (entries, rows) = doc_names(doc);
        assert_eq!(
            entries.iter().map(String::as_str).collect::<Vec<_>>(),
            ["SYNTH_A", "SYNTH_E"]
        );
        assert_eq!(
            rows.iter().map(String::as_str).collect::<Vec<_>>(),
            ["SYNTH_A"]
        );
    }

    #[test]
    fn a_prose_mention_does_not_document_a_lever() {
        let s = scan_of("let a = env::var(\"SYNTH_ONE\"); let b = env::var(\"SYNTH_TWO\");\n");
        let doc = "| `SYNTH_ONE` | x |\n### `SYNTH_ONE`\nThis also covers SYNTH_TWO.\n";
        let v = judge(&s, doc);
        assert_eq!((v.levers, v.documented), (2, 1));
        assert_eq!(v.findings.len(), 1);
        assert!(v.findings[0].contains("SYNTH_TWO") && v.findings[0].contains("undocumented"));
    }

    #[test]
    fn a_stale_entry_or_row_is_a_finding() {
        let s = scan_of("let a = env::var(\"SYNTH_ONE\");\n");
        let doc = "| `SYNTH_ONE` | x |\n| `SYNTH_GONE` | x |\n### `SYNTH_ONE`\n### `SYNTH_GONE`\n";
        let v = judge(&s, doc);
        assert_eq!(v.documented, 1);
        assert!(
            v.findings
                .iter()
                .any(|f| f.contains("SYNTH_GONE") && f.contains("stale"))
        );
        // Entry without a row, row without an entry.
        let v = judge(
            &s,
            "| `SYNTH_ONE` | x |\n| `SYNTH_ROW` | x |\n### `SYNTH_ONE`\n",
        );
        assert!(
            v.findings
                .iter()
                .any(|f| f.contains("SYNTH_ROW") && f.contains("no entry"))
        );
        let v = judge(&s, "### `SYNTH_ONE`\n");
        assert!(
            v.findings
                .iter()
                .any(|f| f.contains("SYNTH_ONE") && f.contains("no inventory-table row"))
        );
    }

    #[test]
    fn a_clean_doc_has_no_findings() {
        let s = scan_of("let a = env::var(\"SYNTH_ONE\");\n");
        let v = judge(&s, "| `SYNTH_ONE` | x |\n### `SYNTH_ONE`\n");
        assert_eq!(
            v,
            Verdict {
                levers: 1,
                documented: 1,
                findings: vec![]
            }
        );
    }

    #[test]
    fn an_empty_tree_scans_to_an_empty_population() {
        // main() maps this to exit 2; the scan itself must report it as empty.
        let s =
            scan_of("fn nothing() {}\n#[cfg(test)]\nmod tests { const A: &str = \"SYNTH_X\"; }\n");
        assert!(s.names.is_empty());
    }

    #[test]
    fn the_fixture_tree_is_refused_naming_the_planted_lever() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lever-docs");
        let scan = scan_root(&root).unwrap();
        let doc = std::fs::read_to_string(root.join("docs/levers.md")).unwrap();
        let v = judge(&scan, &doc);
        assert!(
            v.findings
                .iter()
                .any(|f| f.contains("SYNTH_PLANTED_UNDOCUMENTED")),
            "{:?}",
            v.findings
        );
    }
}
