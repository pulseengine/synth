//! Equivalence harness: `scripts/oracle_wiring_check.py` (the REFERENCE) against
//! its Rust port, `oracle-wiring-check`.
//!
//! The port is a rewrite that must not change behaviour, and the only honest
//! proof of that is the old implementation itself. Every case below runs BOTH
//! on the same tree and asserts byte-identical stdout, the same exit code, the
//! same `--json` file and the same `$GITHUB_STEP_SUMMARY` append.
//!
//! Cases:
//!   * the real tree, under every flag the gate takes, and `--floor-base`
//!     against real history;
//!   * a seeded corpus of MUTATED trees: a skeleton (scripts/repro,
//!     .github/workflows and the three Python files, as a one-commit git repo)
//!     copied per case and edited 1-3 times — declarations deleted, duplicated
//!     and rewritten, floors raised and lowered, shrink waivers and tombstones
//!     right and wrong, scripts deleted and added (dotfiles included), invalid
//!     UTF-8 and exotic line breaks in headers, workflow steps commented out or
//!     turned into `echo`, generated workflows carrying every YAML scalar type
//!     in `with:`/`env:`, and unparsable workflows.
//!
//! The harness FAILS, never skips, when the reference cannot run (no Python, no
//! `rivet`). The planted-mutant phase proves it can fail: three planted behaviour
//! changes in the reference must each make cases differ (the third loosens the
//! oracle-matrix rule).
//!
//! A BINARY, not an integration test, on purpose: an integration test in this
//! crate builds its dev-dependencies, which are the whole compiler. Build and
//! run (from the repo root; exit 0 = equivalent, 1 = a difference or an
//! undetected mutant):
//!
//!     cargo build -p synth-oracle --features owc-equivalence \
//!         --bin oracle-wiring-check --bin owc-equivalence
//!     target/debug/owc-equivalence
//!
//! ONE named normalisation: the text after `regex does not compile: ` (Python's
//! `re.error` wording vs the Rust `regex` crate's). It is counted and printed.
//! NOT compared: stderr (usage errors, the VACUOUS exits and an unparsable
//! workflow print there), and `--help` text.
//!
//! Knobs: `OWC_PYTHON` (default `python3`), `OWC_CASES` (default 250),
//! `OWC_SEED` (default 0x5eed). The reference reads YAML through `rivet`
//! (`$RIVET` or PATH), as it does in CI.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The port under test: the `oracle-wiring-check` built beside this binary.
fn port_bin() -> PathBuf {
    let me = std::env::current_exe().expect("current_exe");
    let p = me.with_file_name(format!(
        "oracle-wiring-check{}",
        std::env::consts::EXE_SUFFIX
    ));
    assert!(
        p.is_file(),
        "the port is not built beside the harness: {}",
        p.display()
    );
    p
}

/// The checkout the harness was built from (the reference and the real tree).
fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("repo root")
}

fn python() -> String {
    std::env::var("OWC_PYTHON").unwrap_or_else(|_| "python3".to_string())
}

fn env_num(name: &str, default: u64) -> u64 {
    match std::env::var(name) {
        Ok(v) => {
            let v = v.trim();
            if let Some(h) = v.strip_prefix("0x") {
                u64::from_str_radix(h, 16).expect("hex knob")
            } else {
                v.parse().expect("numeric knob")
            }
        }
        Err(_) => default,
    }
}

// ---------------------------------------------------------------------------
// deterministic PRNG (splitmix64): a red case reproduces from its seed
// ---------------------------------------------------------------------------
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick<'a, T>(&mut self, v: &'a [T]) -> &'a T {
        &v[self.below(v.len())]
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

// ---------------------------------------------------------------------------
// trees
// ---------------------------------------------------------------------------
fn copy_dir(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for e in fs::read_dir(src).unwrap() {
        let e = e.unwrap();
        let p = e.path();
        let to = dst.join(e.file_name());
        if p.is_dir() {
            copy_dir(&p, &to);
        } else {
            fs::copy(&p, &to).unwrap();
        }
    }
}

fn git(dir: &Path, args: &[&str]) {
    let st = Command::new("git")
        .args(["-c", "user.name=owc", "-c", "user.email=owc@invalid"])
        .args(["-c", "commit.gpgsign=false", "-c", "core.autocrlf=false"])
        // No background gc or maintenance: copy_dir reads this .git while a
        // detached auto-gc could still be rewriting it.
        .args(["-c", "gc.auto=0", "-c", "maintenance.auto=false"])
        .arg("-C")
        .arg(dir)
        .args(args)
        .output()
        .expect("git");
    assert!(
        st.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&st.stderr)
    );
}

/// A one-commit git repo holding exactly what the gate reads.
fn skeleton(base: &Path) -> PathBuf {
    let root = repo_root();
    let s = base.join("skel");
    copy_dir(&root.join("scripts/repro"), &s.join("scripts/repro"));
    copy_dir(
        &root.join(".github/workflows"),
        &s.join(".github/workflows"),
    );
    for f in ["oracle_wiring_check.py", "oracle_run.py", "rivet_yaml.py"] {
        fs::copy(root.join("scripts").join(f), s.join("scripts").join(f)).unwrap();
    }
    if root.join(MATRIX_DATA).is_file() {
        fs::copy(root.join(MATRIX_DATA), s.join(MATRIX_DATA)).unwrap();
    }
    git(&s, &["init", "-q"]);
    git(&s, &["add", "-A"]);
    git(&s, &["commit", "-q", "-m", "base"]);
    s
}

// ---------------------------------------------------------------------------
// one run of one implementation
// ---------------------------------------------------------------------------
#[derive(PartialEq, Debug)]
struct Outcome {
    code: i32,
    stdout: Vec<u8>,
    json: Option<Vec<u8>>,
    summary: Option<Vec<u8>>,
}

struct Case {
    args: Vec<String>,
    json: bool,
    summary: bool,
}

fn run_one(tree: &Path, out: &Path, reference: bool, case: &Case) -> Outcome {
    let tag = if reference { "py" } else { "rs" };
    let json = out.join(format!("{tag}.json"));
    let summ = out.join(format!("{tag}.summary.md"));
    let _ = fs::remove_file(&json);
    let _ = fs::remove_file(&summ);
    let mut cmd = if reference {
        let mut c = Command::new(python());
        c.arg("scripts/oracle_wiring_check.py");
        c
    } else {
        Command::new(port_bin())
    };
    cmd.args(&case.args);
    if case.json {
        cmd.arg("--json").arg(&json);
    }
    cmd.current_dir(tree).env_remove("GITHUB_STEP_SUMMARY");
    if case.summary {
        cmd.env("GITHUB_STEP_SUMMARY", &summ);
    }
    let o = cmd
        .output()
        .unwrap_or_else(|e| panic!("cannot start the {tag} implementation: {e}"));
    let err = String::from_utf8_lossy(&o.stderr);
    if reference
        && (err.contains("RivetNotFound")
            || err.contains("No module named")
            || err.contains("can't open file"))
    {
        panic!("the REFERENCE cannot run — the harness never skips:\n{err}");
    }
    Outcome {
        code: o.status.code().unwrap_or(-1),
        stdout: o.stdout,
        json: fs::read(&json).ok(),
        summary: fs::read(&summ).ok(),
    }
}

/// The one named normalisation: the `re.error` / `regex::Error` wording.
fn normalise(mut o: Outcome, hits: &mut usize) -> Outcome {
    const NEEDLE: &str = "regex does not compile: ";
    let s = String::from_utf8_lossy(&o.stdout).into_owned();
    if s.contains(NEEDLE) {
        let mut out = String::new();
        for line in s.split_inclusive('\n') {
            if let Some(i) = line.find(NEEDLE) {
                *hits += 1;
                out.push_str(&line[..i + NEEDLE.len()]);
                out.push_str("<regex error>");
                if line.ends_with('\n') {
                    out.push('\n');
                }
            } else {
                out.push_str(line);
            }
        }
        o.stdout = out.into_bytes();
    }
    o
}

// ---------------------------------------------------------------------------
// mutations
// ---------------------------------------------------------------------------
fn scripts(tree: &Path) -> Vec<String> {
    let mut v: Vec<String> = fs::read_dir(tree.join("scripts/repro"))
        .unwrap()
        .filter_map(|e| {
            let n = e.unwrap().file_name().into_string().ok()?;
            ((n.ends_with(".py") || n.ends_with(".sh")) && !n.starts_with('.')).then_some(n)
        })
        .collect();
    v.sort();
    v
}

fn lines(b: &[u8]) -> Vec<Vec<u8>> {
    b.split(|&c| c == b'\n').map(|l| l.to_vec()).collect()
}

fn join(ls: &[Vec<u8>]) -> Vec<u8> {
    ls.join(&b'\n')
}

fn find_line(ls: &[Vec<u8>], prefix: &[u8], not: &[u8]) -> Option<usize> {
    ls.iter()
        .position(|l| l.starts_with(prefix) && (not.is_empty() || !l.starts_with(not)))
}

fn floor_in(ls: &[Vec<u8>]) -> u64 {
    find_line(ls, b"# ci-checks:", b"# ci-checks-shrink")
        .and_then(|i| {
            let s = String::from_utf8_lossy(&ls[i]).into_owned();
            s.rsplit(">=").next()?.trim().parse().ok()
        })
        .unwrap_or(7)
}

const REASONS: &[&str] = &[
    "",
    " — todo",
    " — short",
    " — a reason that is long enough for the gate",
    " : N/A",
    " -- ünïcödé reason that is long enough here",
    " —    TBD   ",
    " — 12345678901234567890",
    " — 1234567890123456789",
    " —\ttab\tseparated reason long enough",
];

fn status_line(r: &mut Rng) -> String {
    let st = *r.pick(&[
        "wired",
        "wired",
        "manual (hardware)",
        "manual (toolchain)",
        "manual (nope)",
        "manual",
        "unwired",
        "unwired (slow)",
        "Wired",
        "bogus",
        "MANUAL (Hardware)",
        "wired (red-first)",
    ]);
    let sep = *r.pick(&["# ci-status: ", "#ci-status:", "#  ci-status:   "]);
    format!("{sep}{st}{}", r.pick(REASONS))
}

fn checks_line(r: &mut Rng, floor: u64) -> String {
    let body = match r.below(15) {
        0 => format!("emulations >= {floor}"),
        1 => format!("emulations >= {}", floor.saturating_sub(1)),
        2 => format!("emulations >= {}", floor + 5),
        3 => "wasmtime >= 3".to_string(),
        4 => "compiles >= 2".to_string(),
        5 => r"stdout /^x (\d+) done$/ >= 4".to_string(),
        6 => "stdout /no group here/ >= 1".to_string(),
        7 => "stdout /(a)(b)/ >= 1".to_string(),
        8 => "stdout /([unclosed/ >= 1".to_string(),
        9 => "none".to_string(),
        10 => "none — a reason long enough to bind nothing".to_string(),
        11 => "none — short".to_string(),
        12 => "emulations".to_string(),
        13 => "bogus >= 3".to_string(),
        _ => format!("emulations>={floor}"),
    };
    format!("# ci-checks: {body}")
}

fn shrink_line(r: &mut Rng, floor: u64) -> String {
    let (frm, to) = match r.below(5) {
        0 => (floor + 3, floor),
        1 => (floor, floor.saturating_sub(2)),
        2 => (floor + 1, floor + 1),
        3 => (floor, 0),
        _ => (r.below(2000) as u64, r.below(2000) as u64),
    };
    match r.below(6) {
        0 => format!("# ci-checks-shrink: emulations {frm} -> {to}"),
        1 => format!("# ci-checks-shrink: wasmtime {frm} -> {to} — a reason long enough here"),
        2 => format!("# ci-checks-shrink: emulations {frm} -> {to} — short"),
        _ => format!(
            "# ci-checks-shrink: emulations {frm} -> {to} — {}",
            r.pick(&[
                "the module lost two exports upstream",
                "retired: superseded by the Rust oracle",
                "TODO",
            ])
        ),
    }
}

fn edit_script(tree: &Path, name: &str, f: impl FnOnce(&mut Vec<Vec<u8>>)) {
    let p = tree.join("scripts/repro").join(name);
    let mut ls = lines(&fs::read(&p).unwrap());
    f(&mut ls);
    fs::write(&p, join(&ls)).unwrap();
}

fn tombstone(tree: &Path, name: &str, text: &str) {
    let d = tree.join("scripts/repro/retired");
    fs::create_dir_all(&d).unwrap();
    fs::write(d.join(format!("{name}.retired")), text).unwrap();
}

fn workflows(tree: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = fs::read_dir(tree.join(".github/workflows"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "yml" || x == "yaml"))
        .collect();
    v.sort();
    v
}

const YAML_VALUES: &[&str] = &[
    "true",
    "false",
    "null",
    "~",
    "1",
    "-7",
    "1.0",
    "1e3",
    "0x10",
    "2.5e-8",
    "yes",
    "'quoted scripts/repro/NAME'",
    "\"dq ü\"",
    "[a, 1, true]",
    "{k: v, n: 2}",
    "\"\"",
];

fn generated_workflow(r: &mut Rng, names: &[String]) -> String {
    let mut name = || -> String {
        match r.below(6) {
            0 => "does_not_exist_9999.py".to_string(),
            _ => r.pick(names).clone(),
        }
    };
    let n1 = name();
    let n2 = name();
    let n3 = name();
    let mut r2 = Rng(r.next());
    let v = |r: &mut Rng| r.pick(YAML_VALUES).replace("NAME", &n3);
    let run = match r2.below(7) {
        0 => format!("          echo scripts/repro/{n1}\n"),
        1 => format!("          python scripts/repro/{n1} # run it\n"),
        2 => format!("          # python scripts/repro/{n1}\n"),
        3 => format!("          echo scripts/repro/{n1} | cat\n"),
        4 => format!("          echo a && python3 scripts/repro/{n1}\n"),
        5 => format!("          echo $(cat scripts/repro/{n1})\n          echo; x\n"),
        _ => format!(
            "          python3 scripts/oracle_run.py scripts/repro/{n1}\n          echo done\n"
        ),
    };
    format!(
        "name: zz\non: push\njobs:\n  j1:\n    runs-on: x\n    env:\n      A: {}\n    steps:\n      - run: |\n{run}      - uses: a/b@v1\n        with:\n          k: {}\n          p: scripts/repro/{n2}\n        env:\n          E: {}\n  j2: not-a-mapping\n",
        v(r),
        v(r),
        v(r)
    )
}

const MATRIX_DATA: &str = ".github/oracle-matrix.yaml";

/// Edit the oracle-matrix wiring: the data file, the matrix step in ci.yml,
/// or a second workflow shaped like it. Every branch exercises one condition
/// of `matrix_scripts` / `matrix_runners`.
fn mutate_matrix(r: &mut Rng, tree: &Path, names: &[String]) -> String {
    let data = tree.join(MATRIX_DATA);
    let ci = tree.join(".github/workflows/ci.yml");
    let edit_ci = |from: &str, to: &str| -> bool {
        match fs::read_to_string(&ci) {
            Ok(t) if t.contains(from) => {
                fs::write(&ci, t.replacen(from, to, 1)).unwrap();
                true
            }
            _ => false,
        }
    };
    match r.below(10) {
        0 => {
            let Ok(t) = fs::read_to_string(&data) else {
                return "mx-drop(no-data)".into();
            };
            let entries: Vec<&str> = t.lines().filter(|l| l.contains("- script:")).collect();
            if entries.is_empty() {
                return "mx-drop(none)".into();
            }
            let victim = entries[r.below(entries.len())].to_string();
            let out: Vec<&str> = t.lines().filter(|l| *l != victim).collect();
            fs::write(&data, out.join("\n") + "\n").unwrap();
            "mx-drop".into()
        }
        1 => {
            let n = r.pick(names).clone();
            let form = match r.below(4) {
                0 => format!("  - script: scripts/repro/{n}\n    pool: light\n"),
                1 => format!("  - script: ./scripts/repro/{n}\n    pool: light\n"),
                2 => format!("  - script: '{n}'\n"),
                _ => "  - script: scripts/repro/does_not_exist_9999.py\n".to_string(),
            };
            let mut t = fs::read_to_string(&data)
                .unwrap_or_else(|_| "schema: oracle-matrix/v1\noracles:\n".into());
            if !t.ends_with('\n') {
                t.push('\n');
            }
            fs::write(&data, t + &form).unwrap();
            "mx-add".into()
        }
        2 => {
            let _ = fs::remove_file(&data);
            "mx-nodata".into()
        }
        3 => {
            let bad = r.pick(&[
                "oracles: [\n  a\n",
                "a: 1\na: 2\n",
                "oracles: {script: scripts/repro/x.py}\n",
                "oracles:\n  - 1\n  - x\n  - {script: 3}\n  - {script: [a]}\n  - null\n",
                "- script: scripts/repro/x.py\n",
                "",
                "null\n",
                "oracles: null\n",
            ]);
            fs::write(&data, bad).unwrap();
            "mx-shape".into()
        }
        4 => {
            let to = r.pick(&[
                "ORACLE_SCRIPT: ${{ matrix.other }}",
                "ORACLE_SCRIPT: \"${{ matrix.script }} \"",
                "ORACLE_SCRIPTX: ${{ matrix.script }}",
                "ORACLE_SCRIPT: 7",
            ]);
            let ok = edit_ci("ORACLE_SCRIPT: ${{ matrix.script }}", to);
            format!("mx-env({ok})")
        }
        5 => {
            let to = r.pick(&[
                "run: echo \"$ORACLE_SCRIPT\"",
                "run: true # python scripts/oracle_run.py \"$ORACLE_SCRIPT\"",
                "run: python scripts/oracle_run.py $ORACLE_SCRIPT",
                "run: python scripts/oracle_run.py ${ORACLE_SCRIPT}",
                "run: python scripts/oracle_run.py '$ORACLE_SCRIPT'",
                "run: python scripts/oracle_run.py \"${ORACLE_SCRIPT}\"",
                "run: echo x | python scripts/oracle_run.py \"$ORACLE_SCRIPT\"",
            ]);
            let ok = edit_ci("run: python scripts/oracle_run.py \"$ORACLE_SCRIPT\"", to);
            format!("mx-run({ok})")
        }
        6 => {
            let ok = edit_ci(
                "\"$RUNNER_TEMP/om-target/debug/oracle-matrix\" .github/oracle-matrix.yaml",
                "# \"$RUNNER_TEMP/om-target/debug/oracle-matrix\" .github/oracle-matrix.yaml",
            );
            format!("mx-nomention({ok})")
        }
        _ => {
            let mention = match r.below(3) {
                0 => "      - run: oracle-matrix .github/oracle-matrix.yaml\n",
                1 => "      - run: echo .github/oracle-matrix.yaml\n",
                _ => {
                    "      - uses: a/b@v1\n        with:\n          f: .github/oracle-matrix.yaml\n"
                }
            };
            let step = match r.below(5) {
                4 => {
                    "      - env:\n          ORACLE_SCRIPT: ${{ matrix.script }}\n        run: python x $ORACLE_SCRIPT\n"
                }
                0 => {
                    "      - env:\n          ORACLE_SCRIPT: ${{ matrix.script }}\n        run: python x \"$ORACLE_SCRIPT\"\n"
                }
                1 => {
                    "      - env:\n          ORACLE_SCRIPT: ${{ matrix.script }}\n        with:\n          r: \"$ORACLE_SCRIPT\"\n"
                }
                2 => "      - env: [ORACLE_SCRIPT]\n        run: python x \"$ORACLE_SCRIPT\"\n",
                _ => {
                    "      - env:\n          ORACLE_SCRIPT: ${{ matrix.script }}\n        run: |\n          # \"$ORACLE_SCRIPT\"\n          python x \"$ORACLE_SCRIPT\" # go\n"
                }
            };
            let y = format!(
                "name: zm\non: push\njobs:\n  plan:\n    runs-on: x\n    steps:\n{mention}  legs:\n    runs-on: x\n    steps:\n{step}  odd: 3\n"
            );
            fs::write(tree.join(".github/workflows/zm.yml"), y).unwrap();
            "mx-otherwf".into()
        }
    }
}

fn mutate(r: &mut Rng, tree: &Path) -> String {
    let names = scripts(tree);
    if names.is_empty() {
        return "noop(empty)".into();
    }
    let name = r.pick(&names).clone();
    let k = r.below(130);
    match k {
        100.. => mutate_matrix(r, tree, &names),
        0..=11 => {
            let line = status_line(r);
            let mode = r.below(4);
            edit_script(tree, &name, |ls| {
                match (find_line(ls, b"# ci-status:", b""), mode) {
                    (Some(i), 0) => {
                        ls.remove(i);
                    }
                    (Some(i), 1) => {
                        let l = ls[i].clone();
                        ls.insert(i + 1, l);
                    }
                    (Some(i), _) => ls[i] = line.into_bytes(),
                    (None, _) => ls.insert(1.min(ls.len()), line.into_bytes()),
                }
            });
            format!("status({name},{mode})")
        }
        12..=27 => {
            let mode = r.below(5);
            let mut rr = Rng(r.next());
            edit_script(tree, &name, |ls| {
                let f = floor_in(ls);
                let line = checks_line(&mut rr, f);
                match (find_line(ls, b"# ci-checks:", b"# ci-checks-shrink"), mode) {
                    (Some(i), 0) => {
                        ls.remove(i);
                    }
                    (Some(i), 1) => {
                        let l = ls[i].clone();
                        ls.insert(i, l);
                    }
                    (Some(i), _) => ls[i] = line.into_bytes(),
                    (None, _) => ls.insert(1.min(ls.len()), line.into_bytes()),
                }
            });
            format!("checks({name},{mode})")
        }
        28..=39 => {
            let mut rr = Rng(r.next());
            let twice = r.chance(15);
            edit_script(tree, &name, |ls| {
                let f = floor_in(ls);
                let at = find_line(ls, b"# ci-checks:", b"x")
                    .map_or(1, |i| i + 1)
                    .min(ls.len());
                ls.insert(at, shrink_line(&mut rr, f).into_bytes());
                if twice {
                    ls.insert(at, shrink_line(&mut rr, f).into_bytes());
                }
            });
            format!("shrink({name},{twice})")
        }
        40..=49 => {
            let p = tree.join("scripts/repro").join(&name);
            let f = floor_in(&lines(&fs::read(&p).unwrap()));
            fs::remove_file(&p).unwrap();
            let t = r.below(4);
            match t {
                0 => {}
                1 => tombstone(
                    tree,
                    &name,
                    &format!(
                        "# ci-checks-shrink: emulations {f} -> 0 — retired in the harness case\n"
                    ),
                ),
                2 => tombstone(
                    tree,
                    &name,
                    &format!(
                        "# ci-checks-shrink: emulations {f} -> 3 — retired in the harness case\n"
                    ),
                ),
                _ => tombstone(tree, &name, "no waiver line here\n"),
            }
            format!("delete({name},tomb{t})")
        }
        50..=54 => {
            tombstone(
                tree,
                &name,
                &format!(
                    "# ci-checks-shrink: emulations 5 -> 0 — {}\n",
                    r.pick(&["a live script's tombstone, long", "TODO"])
                ),
            );
            format!("tomb-live({name})")
        }
        55..=63 => {
            let junk: &[u8] = r.pick(&[
                &b"\xff\xfe"[..],
                &b"\x0c"[..],
                &b"\xe2\x80\xa8"[..],
                &b"\x0b"[..],
                &b"\r"[..],
                &b"\xc2\x85"[..],
                &b"\x1c"[..],
                &b" \xe2\x80\x94 "[..],
            ]);
            let junk = junk.to_vec();
            let which = r.below(3);
            edit_script(tree, &name, |ls| {
                let target: &[u8] = match which {
                    0 => b"# ci-status:",
                    1 => b"# ci-checks:",
                    _ => b"#",
                };
                if let Some(i) = find_line(ls, target, b"") {
                    let at = r_mid(&ls[i]);
                    ls[i].splice(at..at, junk.iter().copied());
                }
            });
            format!("bytes({name},{which})")
        }
        64..=71 => {
            let fname = r
                .pick(&[
                    "new_x.py",
                    ".hidden.py",
                    "new_y.sh",
                    "NewZ.py",
                    "ünï.py",
                    "new.txt",
                ])
                .to_string();
            let body = format!(
                "#!/usr/bin/env python3\n{}\n{}\nprint('x')\n",
                status_line(r),
                checks_line(r, 9)
            );
            fs::write(tree.join("scripts/repro").join(&fname), body).unwrap();
            format!("new({fname})")
        }
        72..=81 => {
            let wfs = workflows(tree);
            let wf = r.pick(&wfs).clone();
            let text = fs::read_to_string(&wf).unwrap();
            let mut ls: Vec<String> = text.lines().map(str::to_string).collect();
            let hits: Vec<usize> = ls
                .iter()
                .enumerate()
                .filter(|(_, l)| l.contains("scripts/repro/"))
                .map(|(i, _)| i)
                .collect();
            if hits.is_empty() {
                return "wf-noop".into();
            }
            let i = *r.pick(&hits);
            let indent = ls[i].len() - ls[i].trim_start().len();
            let body = ls[i].trim_start().to_string();
            let how = r.below(3);
            ls[i] = match how {
                0 => format!("{}# {body}", " ".repeat(indent)),
                1 => format!("{}echo {body}", " ".repeat(indent)),
                _ => format!(
                    "{}{}",
                    " ".repeat(indent),
                    body.replace("scripts/repro/", "scripts/repro/gone_")
                ),
            };
            fs::write(&wf, ls.join("\n") + "\n").unwrap();
            format!(
                "wf-edit({},{how})",
                wf.file_name().unwrap().to_string_lossy()
            )
        }
        82..=94 => {
            let y = generated_workflow(r, &names);
            fs::write(tree.join(".github/workflows/zz.yml"), y).unwrap();
            "wf-generated".into()
        }
        95..=97 => {
            let bad = r.pick(&[
                "jobs: [\n  a\n",
                "a: 1\na: 2\n",
                "x: !!binary aGk=\n",
                "--- a\n--- b\n",
            ]);
            fs::write(tree.join(".github/workflows/broken.yaml"), bad).unwrap();
            "wf-broken".into()
        }
        98..=99 => {
            for n in names {
                fs::remove_file(tree.join("scripts/repro").join(n)).unwrap();
            }
            "vacuous".into()
        }
    }
}

fn r_mid(l: &[u8]) -> usize {
    // A char boundary inside the line, past the `#`.
    let mut i = (l.len() / 2).max(1).min(l.len());
    while i < l.len() && (l[i] & 0xC0) == 0x80 {
        i += 1;
    }
    i
}

fn arg_set(r: &mut Rng) -> Case {
    let mut args = vec![];
    if r.chance(80) {
        args.push("--list".to_string());
    }
    match r.below(4) {
        0 => {}
        1 | 2 => args.extend(["--floor-base".to_string(), "HEAD".to_string()]),
        _ => args.extend(["--floor-base".to_string(), "no-such-ref".to_string()]),
    }
    match r.below(4) {
        0 => args.extend(["--min-emulation-floor".to_string(), "0".to_string()]),
        1 => args.push("--min-emulation-floor=99999999".to_string()),
        _ => {}
    }
    Case {
        args,
        json: r.chance(85),
        summary: r.chance(80),
    }
}

// ---------------------------------------------------------------------------
// drivers
// ---------------------------------------------------------------------------
struct Tally {
    cases: usize,
    differing: Vec<String>,
    normalised: usize,
    /// How often each oracle-matrix mutation kind was applied (`mx-*`).
    matrix_kinds: BTreeMap<String, usize>,
}

fn compare(tree: &Path, out: &Path, case: &Case, label: &str, t: &mut Tally) {
    let py = normalise(run_one(tree, out, true, case), &mut t.normalised);
    let rs = normalise(run_one(tree, out, false, case), &mut t.normalised);
    t.cases += 1;
    if py != rs {
        let mut why = vec![];
        if py.code != rs.code {
            why.push(format!("exit {} vs {}", py.code, rs.code));
        }
        if py.stdout != rs.stdout {
            why.push(first_diff("stdout", &py.stdout, &rs.stdout));
        }
        if py.json != rs.json {
            why.push(first_diff(
                "json",
                py.json.as_deref().unwrap_or(b"<none>"),
                rs.json.as_deref().unwrap_or(b"<none>"),
            ));
        }
        if py.summary != rs.summary {
            why.push(first_diff(
                "summary",
                py.summary.as_deref().unwrap_or(b"<none>"),
                rs.summary.as_deref().unwrap_or(b"<none>"),
            ));
        }
        t.differing
            .push(format!("{label} args={:?}: {}", case.args, why.join("; ")));
    }
}

fn first_diff(what: &str, a: &[u8], b: &[u8]) -> String {
    let (a, b) = (String::from_utf8_lossy(a), String::from_utf8_lossy(b));
    for (n, (x, y)) in a.lines().zip(b.lines()).enumerate() {
        if x != y {
            return format!("{what} line {}: py {x:?} | rs {y:?}", n + 1);
        }
    }
    format!(
        "{what}: {} vs {} lines (one is a prefix of the other)",
        a.lines().count(),
        b.lines().count()
    )
}

/// The mutated corpus. `plant` edits the REFERENCE in every case tree.
fn corpus(seed: u64, n: u64, plant: Option<(&str, &str)>) -> Tally {
    let base = tempdir("owc-corpus");
    let skel = skeleton(&base);
    reference_runs_clean(&base, &skel);
    let mut t = Tally {
        cases: 0,
        differing: vec![],
        normalised: 0,
        matrix_kinds: BTreeMap::new(),
    };
    let mut r = Rng(seed);
    for i in 0..n {
        let case_dir = base.join(format!("c{i}"));
        let tree = case_dir.join("tree");
        copy_dir(&skel, &tree);
        if let Some((from, to)) = plant {
            let p = tree.join("scripts/oracle_wiring_check.py");
            let s = fs::read_to_string(&p).unwrap();
            assert!(
                s.contains(from),
                "plant anchor {from:?} not in the reference"
            );
            fs::write(&p, s.replacen(from, to, 1)).unwrap();
        }
        let muts: Vec<String> = (0..1 + r.below(3)).map(|_| mutate(&mut r, &tree)).collect();
        for m in muts.iter().filter(|m| m.starts_with("mx-")) {
            *t.matrix_kinds.entry(m.clone()).or_default() += 1;
        }
        let case = arg_set(&mut r);
        compare(
            &tree,
            &case_dir,
            &case,
            &format!("case {i} [{}]", muts.join(" ")),
            &mut t,
        );
        fs::remove_dir_all(&case_dir).unwrap();
    }
    fs::remove_dir_all(&base).unwrap();
    t
}

/// The reference must RUN on the unmutated skeleton: exit 0 and its summary
/// line. Without this a reference that dies on every case (a `rivet` that is a
/// varve shim refusing a tree with no varve.toml, measured 2026-12-03) reads as
/// 100% "differences" — or, worse, as agreement with a port that dies the same
/// way. Set `RIVET` to the concrete rivet binary, as CI's rivet-yaml action does.
fn reference_runs_clean(base: &Path, skel: &Path) {
    let probe = base.join("probe");
    copy_dir(skel, &probe.join("tree"));
    let case = Case {
        args: vec![],
        json: false,
        summary: false,
    };
    let o = run_one(&probe.join("tree"), &probe, true, &case);
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(
        o.code == 0 && out.starts_with("oracle wiring: "),
        "the REFERENCE does not run cleanly on the unmutated skeleton (exit {}) — \
         the harness never compares against a dead reference. Is RIVET the concrete \
         rivet binary (not a varve shim)? stdout: {out}",
        o.code
    );
    fs::remove_dir_all(&probe).unwrap();
}

fn tempdir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!(
        "{tag}-{}-{}",
        std::process::id(),
        Rng(seed_now()).next()
    ));
    fs::create_dir_all(&d).unwrap();
    d
}

fn seed_now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos() as u64
}

/// Which sources were compared: git blob ids of the port and the reference as
/// they sit in the checkout, and the binary actually run. A shared target dir
/// once made a comparison link the wrong build; this line says which one ran.
fn fingerprint() {
    let root = repo_root();
    let blob = |p: &str| {
        let o = Command::new("git")
            .arg("-C")
            .arg(&root)
            .args(["hash-object", p])
            .output()
            .expect("git hash-object");
        String::from_utf8_lossy(&o.stdout).trim().to_string()
    };
    println!(
        "fingerprint: port crates/synth-oracle/src/bin/oracle-wiring-check.rs {}, reference scripts/oracle_wiring_check.py {}, binary {}",
        blob("crates/synth-oracle/src/bin/oracle-wiring-check.rs"),
        blob("scripts/oracle_wiring_check.py"),
        port_bin().display()
    );
}

fn main() {
    fingerprint();
    let equivalent = std::panic::catch_unwind(port_is_equivalent_to_the_reference).is_ok();
    let potent = std::panic::catch_unwind(planted_mutants_are_detected).is_ok();
    println!(
        "OWC-EQUIVALENCE equivalent={} mutants-detected={}",
        if equivalent { "yes" } else { "NO" },
        if potent { "yes" } else { "NO" }
    );
    std::process::exit(if equivalent && potent { 0 } else { 1 });
}

fn port_is_equivalent_to_the_reference() {
    let root = repo_root();
    let mut t = Tally {
        cases: 0,
        differing: vec![],
        normalised: 0,
        matrix_kinds: BTreeMap::new(),
    };

    // 1. The real tree, every flag, and --floor-base over real history.
    let out = tempdir("owc-real");
    let mut real: Vec<Vec<&str>> = vec![
        vec![],
        vec!["--list"],
        vec!["--min-emulation-floor", "0"],
        vec!["--min-emulation-floor", "999999999"],
        vec!["--min-emulation-floor", " +12 "],
        vec!["--floor-base", "HEAD"],
        vec!["--floor-base", "no-such-ref"],
        vec!["--floor-base=HEAD", "--list"],
        vec!["--list", "--floor-base", "HEAD~1"],
        vec!["--floor-base", "HEAD~25"],
    ];
    real.push(vec!["--floor-base", "v0.91.0"]);
    for args in &real {
        for (json, summary) in [(true, true), (false, false)] {
            let case = Case {
                args: args.iter().map(|s| s.to_string()).collect(),
                json,
                summary,
            };
            compare(&root, &out, &case, "real tree", &mut t);
        }
    }
    fs::remove_dir_all(&out).unwrap();
    let real_n = t.cases;

    // 2. The mutated corpus.
    let seed = env_num("OWC_SEED", 0x5eed);
    let n = env_num("OWC_CASES", 250);
    let c = corpus(seed, n, None);
    t.cases += c.cases;
    t.normalised += c.normalised;
    t.differing.extend(c.differing);

    println!(
        "equivalence: {} of {} cases identical ({real_n} on the real tree, {} mutated, seed {seed:#x}); {} line(s) normalised (regex compile-error wording)",
        t.cases - t.differing.len(),
        t.cases,
        c.cases,
        t.normalised
    );
    let applied: usize = c.matrix_kinds.values().sum();
    println!(
        "oracle-matrix mutations: {applied} applied ({})",
        c.matrix_kinds
            .iter()
            .map(|(k, v)| format!("{k}: {v}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    for d in t.differing.iter().take(15) {
        println!("DIFFERS {d}");
    }
    assert!(
        t.differing.is_empty(),
        "{} case(s) differ",
        t.differing.len()
    );
    assert!(t.cases as u64 >= n, "the corpus ran fewer cases than asked");
}

/// The harness must be able to fail. Three behaviour changes planted in the
/// REFERENCE must each make the comparison red on part of the corpus.
fn planted_mutants_are_detected() {
    let seed = env_num("OWC_SEED", 0x5eed);
    let n = env_num("OWC_CASES", 250).min(120);
    for (from, to) in [
        ("MIN_REASON_CHARS = 20", "MIN_REASON_CHARS = 21"),
        (
            "if h is not None and h >= b:",
            "if h is not None and h > b:",
        ),
        // The matrix rule: accept an unquoted (or any) mention of the variable.
        (
            "if any(f'\"${MATRIX_ENV}\"' in c for c in",
            "if any(MATRIX_ENV in c for c in",
        ),
    ] {
        let t = corpus(seed, n, Some((from, to)));
        println!(
            "planted mutant {from:?} -> {to:?}: {} of {} cases differ",
            t.differing.len(),
            t.cases
        );
        assert!(
            !t.differing.is_empty(),
            "planted mutant {from:?} -> {to:?} went UNDETECTED over {} cases — the harness cannot fail",
            t.cases
        );
    }
}
