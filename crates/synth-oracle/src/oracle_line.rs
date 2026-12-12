//! One `ORACLE ...` summary line, written whole (#1848).
//!
//! The oracle tests print a summary line per leg (`ORACLE kiln-probe: 6048
//! cases agree ...`) and `oracle-kiln.yml` pins those lines exactly. An
//! `eprintln!` with format arguments is several `write` calls on the
//! unbuffered stderr, and under `cargo test -- --nocapture 2>&1 | tee` libtest's
//! stdout (`test NAME ... ok`) lands between them, so a line can come out as
//! `ORACLE x: test foo ... 27 cases ... ok65536` on a run where every test
//! passed.
//!
//! [`oracle_line`] builds the whole line, `\n` included, and:
//!
//! * writes it to stderr with ONE `write_all` on a locked handle, so the log a
//!   person reads still carries it (a small write to a pipe is not split);
//! * if [`LINES_FILE_ENV`] (`ORACLE_LINES_FILE`) names a file, appends the same
//!   bytes to it with ONE `write_all` on a handle opened in append mode
//!   (`O_APPEND`), so concurrent tests never interleave inside a line. CI pins
//!   the lines in THAT file, which holds nothing but whole `ORACLE` lines and
//!   so does not depend on how stdout and stderr interleave in the log.
//!
//! Writing straight to the stderr handle bypasses libtest's output capture,
//! so without `--nocapture` the line is printed anyway; that is deliberate
//! (one line per leg, and CI runs with `--nocapture`).
//!
//! The variable is deliberately not `SYNTH_*`: those name compiler levers,
//! and the `lever-docs` gate requires each one read in non-test code to be
//! documented as one.

use std::fs::OpenOptions;
use std::io::Write;
use std::path::Path;

/// The environment variable naming the file [`oracle_line`] appends to.
pub const LINES_FILE_ENV: &str = "ORACLE_LINES_FILE";

/// Emit one oracle summary line: whole to stderr, and whole to the file named
/// by `ORACLE_LINES_FILE` when that is set. `line` carries no trailing
/// newline. Panics (failing the calling test) if the lines file cannot be
/// opened or written: a silently missing line would only resurface as a CI
/// pin failure with no cause attached.
pub fn oracle_line(line: &str) {
    let file = std::env::var_os(LINES_FILE_ENV);
    oracle_line_to(line, file.as_deref().map(Path::new));
}

/// [`oracle_line`] with the lines file given explicitly (`None`: stderr
/// only). The environment-reading wrapper is the one tests call; this form
/// exists so the helper can be tested without mutating the process
/// environment.
pub fn oracle_line_to(line: &str, file: Option<&Path>) {
    let mut bytes = String::with_capacity(line.len() + 1);
    bytes.push_str(line);
    bytes.push('\n');
    std::io::stderr()
        .lock()
        .write_all(bytes.as_bytes())
        .expect("oracle_line: writing to stderr");
    if let Some(path) = file {
        let mut f = OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .unwrap_or_else(|e| panic!("oracle_line: opening {}: {e}", path.display()));
        f.write_all(bytes.as_bytes())
            .unwrap_or_else(|e| panic!("oracle_line: appending to {}: {e}", path.display()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Writers through the helper race threads printing to stdout; every line
    /// in the file must be whole, and there must be exactly as many as were
    /// written.
    // rivet: verifies RQ-92-ORACLELINES
    #[test]
    fn concurrent_lines_land_whole() {
        const WRITERS: usize = 8;
        const PER_WRITER: usize = 25;
        let path =
            std::env::temp_dir().join(format!("synth-oracle-line-test-{}.txt", std::process::id()));
        let _ = std::fs::remove_file(&path);
        let mut handles = Vec::new();
        for t in 0..WRITERS {
            let p = path.clone();
            handles.push(std::thread::spawn(move || {
                for i in 0..PER_WRITER {
                    oracle_line_to(
                        &format!(
                            "oracle-line self-test: writer {t} line {i} {}",
                            "x".repeat(64)
                        ),
                        Some(&p),
                    );
                }
            }));
        }
        for t in 0..4 {
            handles.push(std::thread::spawn(move || {
                for i in 0..PER_WRITER {
                    print!("stdout noise {t} {i} ");
                    println!("ok");
                }
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        assert!(text.ends_with('\n'));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), WRITERS * PER_WRITER);
        let tail = "x".repeat(64);
        let mut seen = std::collections::BTreeSet::new();
        for l in &lines {
            let rest = l
                .strip_prefix("oracle-line self-test: writer ")
                .unwrap_or_else(|| panic!("torn line: {l:?}"));
            let mut it = rest.split(' ');
            let t: usize = it.next().unwrap().parse().unwrap();
            assert_eq!(it.next(), Some("line"), "torn line: {l:?}");
            let i: usize = it.next().unwrap().parse().unwrap();
            assert_eq!(it.next(), Some(tail.as_str()), "torn line: {l:?}");
            assert_eq!(it.next(), None, "torn line: {l:?}");
            assert!(seen.insert((t, i)), "duplicate line: {l:?}");
        }
        assert_eq!(seen.len(), WRITERS * PER_WRITER);
    }
}
