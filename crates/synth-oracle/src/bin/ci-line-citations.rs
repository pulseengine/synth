//! `ci-line-citations`: refuses a citation of a `ci.yml` LINE NUMBER.
//!
//! A reference of the form `ci.yml:<digits>` points into a workflow of several
//! thousand lines and goes stale on the next edit that adds or removes a line
//! above it; the sentence keeps reading as true while naming a different step
//! (the v0.72 and v0.88 reviews each recorded one such drift). Cite the JOB or
//! STEP NAME instead, which survives edits.
//!
//! Population: every file `git ls-files` lists under the repo root, read as
//! text; a file with a NUL byte is binary and skipped, a file the index lists
//! but the tree lacks (a staged deletion) is skipped and counted, any other
//! read error is exit 2. EXCLUDED, by name and documented here so the rule is
//! not silent:
//!   * this checker's own source (it must spell the pattern), and
//!   * `crates/synth-oracle/tests/fixtures/ci-line-citations/` (the planted
//!     negative control, which cites a line on purpose).
//!
//! Only `ci.yml` is gated. A measurement at authoring found 15 line-number
//! citations of OTHER workflows (release.yml, spec-suite.yml, ...) beside 48
//! of ci.yml; those were left as they are.
//!
//! Usage:
//!     ci-line-citations [ROOT]          scan the git population of ROOT (default .)
//!     ci-line-citations --paths FILE... scan exactly these files (no exclusions)
//! Exit 0 = no citation; 1 = refused (`path:line: <citation>` per finding);
//! 2 = usage, git failure or I/O error (never an empty population).
//! Both modes end with `ci-line-citations: N file(s) scanned, M finding(s)`
//! so CI can pin that the scan was not vacuous.

use std::path::{Path, PathBuf};
use std::process::{Command, exit};

use regex::Regex;

/// Path prefixes (repo-relative, `/`-separated) the default scan skips.
const EXCLUDED_PREFIXES: &[&str] = &[
    "crates/synth-oracle/src/bin/ci-line-citations.rs",
    "crates/synth-oracle/tests/fixtures/ci-line-citations/",
];

/// `ci.yml:` + digits, not preceded by a name character (so `foo-ci.yml:3`,
/// another file, is not matched). A range `ci.yml:12-30` matches on its start.
const PATTERN: &str = r"(?:^|[^A-Za-z0-9_-])(ci\.yml:[0-9]+)";

#[derive(Debug, PartialEq, Eq)]
struct Finding {
    line: usize,
    citation: String,
}

/// Every citation in `text`, with its 1-based line number.
fn scan_text(re: &Regex, text: &str) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, l) in text.lines().enumerate() {
        for c in re.captures_iter(l) {
            out.push(Finding {
                line: i + 1,
                citation: c[1].to_string(),
            });
        }
    }
    out
}

fn is_excluded(rel: &str) -> bool {
    EXCLUDED_PREFIXES.iter().any(|p| rel.starts_with(p))
}

/// `git ls-files -z` of `root`, split on NUL. A git failure is an error, not
/// an empty list.
fn tracked_files(root: &Path) -> Result<Vec<String>, String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["ls-files", "-z"])
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git ls-files failed ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let files: Vec<String> = out
        .stdout
        .split(|b| *b == 0)
        .filter(|s| !s.is_empty())
        .map(|s| String::from_utf8_lossy(s).into_owned())
        .collect();
    if files.is_empty() {
        return Err("git ls-files listed no files (not a repository root?)".into());
    }
    Ok(files)
}

#[derive(Debug, Default)]
struct Report {
    scanned: usize,
    skipped: usize,
    findings: Vec<(String, Finding)>,
}

/// Scan `(display name, on-disk path)` pairs.
fn scan_files(re: &Regex, files: &[(String, PathBuf)]) -> Result<Report, String> {
    let mut r = Report::default();
    for (name, path) in files {
        let bytes = match std::fs::read(path) {
            Ok(b) => b,
            // A tracked path that is a directory (submodule) or deleted in the
            // tree is not text we can read; count it, do not fail.
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                r.skipped += 1;
                continue;
            }
            Err(_) if path.is_dir() => {
                r.skipped += 1;
                continue;
            }
            Err(e) => return Err(format!("cannot read {name}: {e}")),
        };
        if bytes.contains(&0) {
            r.skipped += 1;
            continue;
        }
        r.scanned += 1;
        let text = String::from_utf8_lossy(&bytes);
        for f in scan_text(re, &text) {
            r.findings.push((name.clone(), f));
        }
    }
    Ok(r)
}

fn run(args: &[String]) -> Result<Report, String> {
    let re = Regex::new(PATTERN).expect("pattern");
    if args.first().map(String::as_str) == Some("--paths") {
        if args.len() < 2 {
            return Err("usage".into());
        }
        let files: Vec<(String, PathBuf)> = args[1..]
            .iter()
            .map(|p| (p.clone(), PathBuf::from(p)))
            .collect();
        return scan_files(&re, &files);
    }
    if args.len() > 1 || args.first().is_some_and(|a| a.starts_with('-')) {
        return Err("usage".into());
    }
    let root = PathBuf::from(args.first().map_or(".", String::as_str));
    let files: Vec<(String, PathBuf)> = tracked_files(&root)?
        .into_iter()
        .filter(|rel| !is_excluded(rel))
        .map(|rel| {
            let p = root.join(&rel);
            (rel, p)
        })
        .collect();
    scan_files(&re, &files)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Err(e) if e == "usage" => {
            eprintln!("usage: ci-line-citations [ROOT] | ci-line-citations --paths FILE...");
            exit(2);
        }
        Err(e) => {
            eprintln!("ci-line-citations: {e}");
            exit(2);
        }
        Ok(r) => {
            for (name, f) in &r.findings {
                println!("{name}:{}: {}", f.line, f.citation);
            }
            println!(
                "ci-line-citations: {} file(s) scanned, {} skipped (binary or absent), {} finding(s)",
                r.scanned,
                r.skipped,
                r.findings.len()
            );
            if r.scanned == 0 {
                eprintln!("ci-line-citations: no file scanned; refusing an empty population");
                exit(2);
            }
            if !r.findings.is_empty() {
                println!(
                    "ci-line-citations: REFUSED {} citation(s) of a ci.yml line number; cite the job or step name instead",
                    r.findings.len()
                );
                exit(1);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn re() -> Regex {
        Regex::new(PATTERN).unwrap()
    }

    #[test]
    fn finds_plain_and_workflow_path_citations() {
        let t = "a ci.yml:12 b\n`.github/workflows/ci.yml:4021–4074` c\n";
        let f = scan_text(&re(), t);
        assert_eq!(
            f,
            vec![
                Finding {
                    line: 1,
                    citation: "ci.yml:12".into()
                },
                Finding {
                    line: 2,
                    citation: "ci.yml:4021".into()
                },
            ]
        );
    }

    #[test]
    fn finds_two_on_one_line() {
        assert_eq!(scan_text(&re(), "ci.yml:1 and (ci.yml:2)").len(), 2);
    }

    #[test]
    fn ignores_names_without_a_line_number() {
        assert!(
            scan_text(
                &re(),
                "ci.yml job `claim-check`; ci.yml: no digits; ci.yml:"
            )
            .is_empty()
        );
    }

    #[test]
    fn ignores_other_files_with_a_ci_suffix() {
        assert!(scan_text(&re(), "foo-ci.yml:3 and my_ci.yml:4 and xci.yml:5").is_empty());
    }

    #[test]
    fn exclusions_are_exactly_the_checker_and_its_fixtures() {
        assert!(is_excluded(
            "crates/synth-oracle/src/bin/ci-line-citations.rs"
        ));
        assert!(is_excluded(
            "crates/synth-oracle/tests/fixtures/ci-line-citations/planted.md"
        ));
        assert!(!is_excluded(
            "crates/synth-oracle/tests/fixtures/oracle-matrix/x.yaml"
        ));
        assert!(!is_excluded("docs/ci/ci-line-citations.md"));
    }

    fn tmp(tag: &str) -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("ci-line-citations-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn paths_mode_refuses_a_planted_file_and_counts_the_population() {
        let d = tmp("paths");
        let bad = d.join("planted.md");
        let good = d.join("good.md");
        let bin = d.join("blob.bin");
        std::fs::write(&bad, "x\nsee ci.yml:77\n").unwrap();
        std::fs::write(&good, "job `claim-check`\n").unwrap();
        std::fs::write(&bin, b"ci.yml:9\0\x01").unwrap();
        let files: Vec<(String, PathBuf)> = [&bad, &good, &bin]
            .iter()
            .map(|p| (p.display().to_string(), (*p).clone()))
            .collect();
        let r = scan_files(&re(), &files).unwrap();
        assert_eq!((r.scanned, r.skipped, r.findings.len()), (2, 1, 1));
        assert_eq!(r.findings[0].1.line, 2);
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn directories_and_absent_files_are_skipped_and_counted() {
        let d = tmp("err");
        // A directory named like a file is skipped (submodule shape) ...
        let sub = d.join("sub");
        std::fs::create_dir_all(&sub).unwrap();
        let r = scan_files(&re(), &[("sub".into(), sub)]).unwrap();
        assert_eq!((r.scanned, r.skipped), (0, 1));
        // ... and an absent file is skipped and counted.
        let r = scan_files(&re(), &[("gone".into(), d.join("gone"))]).unwrap();
        assert_eq!((r.scanned, r.skipped), (0, 1));
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn git_failure_is_an_error_not_an_empty_population() {
        let d = tmp("nogit");
        // Not a repository (temp dirs are outside any work tree).
        assert!(tracked_files(&d).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }
}
