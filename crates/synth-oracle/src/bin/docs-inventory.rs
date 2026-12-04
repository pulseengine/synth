//! `docs-inventory`: builds `docs-inventory.json` (schema `docs-inventory.v1`,
//! the docs-contribution skill) from synth's docs snippets.
//!
//! Every page in the inventory is one that a snippet under `docs/snippets/<id>/`
//! names in its `page` file. Everything else is derived from the page file at
//! this commit:
//!
//! * `id`: the path under `docs/` without `.md` (`how-to/lower-cortex-m-relocatable`);
//! * `diataxis`: from its top directory (`tutorials/` -> tutorial, `how-to/`,
//!   `reference/`, `explanation/`); a page anywhere else is refused;
//! * `title`: its first `# ` heading; `anchors`: its `<a id="...">` tags, in order;
//! * `sha256`: over the file's bytes.
//!
//! Every snippet is `tested`: ci.yml's `docs-snippets` job runs each one
//! (scripts/docs_snippets.sh) on every commit, so the tagged commit ran them.
//! `bench-recorded` snippets are not supported yet and are refused.
//!
//! Usage (from the repo root):
//!     docs-inventory --version <x.y.z> [--snippets <dir>] [-o <file>]
//! Exit 0 = written (stdout when no -o); 1 = refused (a reason per line);
//! 2 = usage. An inventory with no pages is refused.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::exit;

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

const DIATAXIS: &[(&str, &str)] = &[
    ("tutorials", "tutorial"),
    ("how-to", "how-to"),
    ("reference", "reference"),
    ("explanation", "explanation"),
];

#[derive(Debug, Default)]
struct Page {
    snippets: Vec<String>,
}

fn diataxis_of(page_id: &str) -> Option<&'static str> {
    let top = page_id.split('/').next()?;
    DIATAXIS.iter().find(|(d, _)| *d == top).map(|(_, t)| *t)
}

fn title_of(text: &str) -> Option<String> {
    text.lines()
        .find_map(|l| l.strip_prefix("# "))
        .map(|t| t.trim().to_string())
        .filter(|t| !t.is_empty())
}

fn anchors_of(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find("<a id=\"") {
        rest = &rest[i + 7..];
        if let Some(j) = rest.find('"') {
            out.push(rest[..j].to_string());
            rest = &rest[j..];
        }
    }
    out
}

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Build the inventory. `root` is the repository root.
fn build(root: &Path, snippets: &Path, version: &str) -> Result<Value, Vec<String>> {
    let mut errs = Vec::new();
    let mut pages: BTreeMap<String, Page> = BTreeMap::new();
    let mut dirs: Vec<_> = match std::fs::read_dir(snippets) {
        Ok(rd) => rd
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect(),
        Err(e) => return Err(vec![format!("cannot read {}: {e}", snippets.display())]),
    };
    dirs.sort();
    for d in &dirs {
        let id = d
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        if let Ok(ev) = std::fs::read_to_string(d.join("evidence"))
            && ev.trim() != "tested"
        {
            errs.push(format!(
                "snippet {id}: evidence {:?} is not supported (only `tested`)",
                ev.trim()
            ));
            continue;
        }
        let page = match std::fs::read_to_string(d.join("page")) {
            Ok(p) => p.trim().to_string(),
            Err(_) => {
                errs.push(format!("snippet {id}: no `page` file"));
                continue;
            }
        };
        let Some(page_id) = page
            .strip_prefix("docs/")
            .and_then(|p| p.strip_suffix(".md"))
        else {
            errs.push(format!("snippet {id}: page {page:?} is not docs/<...>.md"));
            continue;
        };
        pages
            .entry(page_id.to_string())
            .or_default()
            .snippets
            .push(id);
    }
    if pages.is_empty() && errs.is_empty() {
        errs.push(format!(
            "no snippets under {}: an inventory of nothing links nothing",
            snippets.display()
        ));
    }
    let mut out = Vec::new();
    for (page_id, p) in &pages {
        let path = format!("docs/{page_id}.md");
        let Some(kind) = diataxis_of(page_id) else {
            errs.push(format!(
                "page {path}: not under docs/tutorials, docs/how-to, docs/reference or docs/explanation"
            ));
            continue;
        };
        let bytes = match std::fs::read(root.join(&path)) {
            Ok(b) => b,
            Err(_) => {
                errs.push(format!("page {path}: does not exist"));
                continue;
            }
        };
        let text = String::from_utf8_lossy(&bytes);
        let Some(title) = title_of(&text) else {
            errs.push(format!("page {path}: no `# ` title"));
            continue;
        };
        let mut snippets = p.snippets.clone();
        snippets.sort();
        out.push(json!({
            "id": page_id,
            "title": title,
            "diataxis": kind,
            "path": path,
            "anchors": anchors_of(&text),
            "sha256": sha256_hex(&bytes),
            "snippets": snippets
                .iter()
                .map(|s| json!({"id": s, "evidence": "tested"}))
                .collect::<Vec<_>>(),
        }));
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    Ok(json!({
        "schema": "docs-inventory.v1",
        "repo": "synth",
        "version": version,
        "pages": out,
    }))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut version = None;
    let mut snippets = "docs/snippets".to_string();
    let mut output = None;
    let mut i = 0;
    while i < args.len() {
        let next = args.get(i + 1).cloned();
        match (args[i].as_str(), next) {
            ("--version", Some(v)) => version = Some(v),
            ("--snippets", Some(v)) => snippets = v,
            ("-o", Some(v)) => output = Some(v),
            _ => {
                eprintln!("usage: docs-inventory --version <x.y.z> [--snippets <dir>] [-o <file>]");
                exit(2);
            }
        }
        i += 2;
    }
    let Some(version) = version.filter(|v| {
        !v.is_empty()
            && v.chars()
                .all(|c| c.is_ascii_alphanumeric() || ".-+".contains(c))
    }) else {
        eprintln!("docs-inventory: --version is required (a bare version such as 0.92.0)");
        exit(2);
    };
    match build(Path::new("."), Path::new(&snippets), &version) {
        Ok(v) => {
            let text = serde_json::to_string_pretty(&v).expect("json") + "\n";
            match output {
                Some(o) => {
                    if let Err(e) = std::fs::write(&o, &text) {
                        eprintln!("docs-inventory: cannot write {o}: {e}");
                        exit(2);
                    }
                    let n = v["pages"].as_array().map_or(0, |a| a.len());
                    let s: usize = v["pages"].as_array().map_or(0, |a| {
                        a.iter()
                            .map(|p| p["snippets"].as_array().map_or(0, |x| x.len()))
                            .sum()
                    });
                    println!("docs-inventory: {n} page(s), {s} snippet(s) -> {o}");
                }
                None => print!("{text}"),
            }
        }
        Err(errs) => {
            for e in &errs {
                println!("docs-inventory: REFUSED {e}");
            }
            exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(tag: &str) -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("docs-inv-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("docs/how-to")).unwrap();
        std::fs::create_dir_all(d.join("docs/snippets/s1")).unwrap();
        std::fs::write(
            d.join("docs/how-to/p.md"),
            "# Do a thing\n\n<a id=\"one\"></a>\n## One\n<a id=\"two\"></a>\n",
        )
        .unwrap();
        std::fs::write(d.join("docs/snippets/s1/page"), "docs/how-to/p.md\n").unwrap();
        d
    }

    #[test]
    fn derives_a_page_from_its_snippet() {
        let d = tree("ok");
        let v = build(&d, &d.join("docs/snippets"), "0.92.0").unwrap();
        let p = &v["pages"][0];
        assert_eq!(v["schema"], "docs-inventory.v1");
        assert_eq!(p["id"], "how-to/p");
        assert_eq!(p["diataxis"], "how-to");
        assert_eq!(p["title"], "Do a thing");
        assert_eq!(p["anchors"], json!(["one", "two"]));
        assert_eq!(p["snippets"], json!([{"id": "s1", "evidence": "tested"}]));
        assert_eq!(
            p["sha256"],
            sha256_hex(&std::fs::read(d.join("docs/how-to/p.md")).unwrap())
        );
    }

    #[test]
    fn refuses_pages_outside_the_four_kinds_and_missing_pages() {
        let d = tree("bad");
        std::fs::create_dir_all(d.join("docs/notes")).unwrap();
        std::fs::write(d.join("docs/notes/x.md"), "# X\n").unwrap();
        std::fs::write(d.join("docs/snippets/s1/page"), "docs/notes/x.md\n").unwrap();
        let e = build(&d, &d.join("docs/snippets"), "1").unwrap_err();
        assert!(e[0].contains("not under docs/tutorials"), "{e:?}");
        std::fs::write(d.join("docs/snippets/s1/page"), "docs/how-to/gone.md\n").unwrap();
        let e = build(&d, &d.join("docs/snippets"), "1").unwrap_err();
        assert!(e[0].contains("does not exist"), "{e:?}");
        std::fs::write(d.join("docs/snippets/s1/page"), "README.md\n").unwrap();
        let e = build(&d, &d.join("docs/snippets"), "1").unwrap_err();
        assert!(e[0].contains("is not docs/"), "{e:?}");
    }

    #[test]
    fn refuses_an_empty_inventory_and_unsupported_evidence() {
        let d = tree("empty");
        std::fs::remove_dir_all(d.join("docs/snippets/s1")).unwrap();
        let e = build(&d, &d.join("docs/snippets"), "1").unwrap_err();
        assert!(e[0].contains("an inventory of nothing"), "{e:?}");
        let d = tree("bench");
        std::fs::write(d.join("docs/snippets/s1/evidence"), "bench-recorded\n").unwrap();
        let e = build(&d, &d.join("docs/snippets"), "1").unwrap_err();
        assert!(e[0].contains("not supported"), "{e:?}");
    }
}
