#!/usr/bin/env python3
"""Run the arithmetic checks and audit the Lean proofs. Python >= 3.10."""
from argparse import ArgumentParser
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "SquareFrame"
RECORDS = ROOT / "records"
LOCK = json.loads((ROOT / "lake-manifest.json").read_text("utf-8"))
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = {f"SF.{s}_pass._native.native_decide.ax_1_1" for s in ("low", "thin", "walk")}
# Allow compiled decisions only for these exact named facts and consequences.
ALLOWED = {
    "SF."+name:NATIVE for name in
    ("cap_lt","frame_count","strict_polya_of_trial","strict_polya_of_fourier",
     "strict_polya_of_weak_data","strict_polya_area","strict_polya_minmax",
     "original_offset","uniform_polya","strict_polya_sInf_of_subset","strict_polya_sInf")
}
for ax in NATIVE:
    ALLOWED[ax.split("._native.")[0]] = {ax}
ALLOWED["SF.middle"] = ALLOWED["SF.walk_pass"]


def require(ok, where):
    if not ok:
        raise RuntimeError(where)


def run(*cmd, stdin=None, threads=None, echo=False):
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    if threads:
        env["LEAN_NUM_THREADS"] = str(threads)
    p = subprocess.run(cmd, cwd=ROOT, env=env, input=stdin, encoding="utf-8",
                       errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if echo or p.returncode:
        print(p.stdout.rstrip(), flush=True)
    require(p.returncode == 0, f"command failed ({p.returncode}): {cmd}")
    return p.stdout.rstrip()


def write(record, name, text):
    if record:
        RECORDS.mkdir(exist_ok=True)
        (RECORDS/name).write_bytes((text.rstrip()+"\n").encode("utf-8"))


def hashes():
    items = (ROOT/"MANIFEST.sha256").read_text("utf-8").splitlines()
    for item in items:
        digest, name = item.split("  ", 1)
        path = (ROOT/name).resolve()
        require(path.is_relative_to(ROOT) and path.is_file(), name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)
    print(f"SHA-256 matched {len(items)} files", flush=True)


def arithmetic(record):
    tests = {"certificates":"PASS: finite arithmetic only.",
             "cross_wall":"PASS: expanded walls",
             "reverse_middle":"PASS: reverse middle",
             "one_sided":"PASS: one-sided checks",
             "rational":"PASS: rational thresholds",
             "threshold":"PASS: threshold jump"}
    outputs = []
    for name, marker in tests.items():
        print(f"Checking {name}", flush=True)
        out = run(sys.executable, "-I", "-B", "-O", "checks/"+name+".py", echo=True)
        require(marker in out, name)
        if name == "certificates":
            require("equal the Lean literals" in out, "Lean data check skipped")
        outputs.append("["+name+"]\n"+out)
    write(record, "arithmetic.log", "\n\n".join(outputs))


def lake_command(opts, tmp):
    cmd = [opts.lake]
    # Optionally use a pre-existing set of checkouts, all at the pinned commits.
    base = opts.packages_dir
    if base:
        packages = []
        for row in LOCK["packages"]:
            path = (base/row["name"]).resolve()
            require((path/".git").exists(), f"missing checkout: {path}")
            rev = run("git", "-C", str(path), "rev-parse", "HEAD")
            require(rev == row["rev"], f"revision mismatch: {row['name']} {rev}")
            packages.append(dict(row, type="path", dir=path.as_posix()))
        f = Path(tmp)/"paths.json"
        f.write_text(json.dumps(dict(LOCK, packages=packages)), encoding="utf-8")
        cmd += ["--packages="+str(f), "--no-cache"]
    return cmd


def selected_sources(kernel):
    # The local library has exactly one namespace and one-line import declarations
    # per file. This inventory is for coverage, not a security sandbox.
    modules = {p.stem:p.read_text("utf-8") for p in SRC.glob("*.lean")}
    def imports(text):
        return set(re.findall(r"^import SquareFrame\.(\w+)$", text, re.M))
    todo = {"Margin","Boundary"} if kernel else imports((ROOT/"SquareFrame.lean").read_text("utf-8"))
    visited = set()
    while todo:
        mod = todo.pop()
        visited.add(mod)
        todo |= imports(modules[mod]) - visited
    if kernel:
        require(not ({"GridPass","Middle"} & visited), "compiled decision in kernel target")
    else:
        require(visited == modules.keys(), f"unimported modules: {modules.keys()-visited}")
    names = {}
    for mod in sorted(visited):
        s = modules[mod]
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe)\b", s), mod)
        ns = re.findall(r"^namespace\s+(\S+)", s, re.M)
        require(len(ns) == 1, mod)
        for theorem in re.findall(r"^theorem\s+(\S+)", s, re.M):
            name = ns[0]+"."+theorem
            require(name not in names, name)
            names[name] = mod
    return names, visited


def audit(cmd, names, kernel, record):
    code = ("import SquareFrame.Margin\nimport SquareFrame.Boundary\n" if kernel
            else "import SquareFrame\n")
    code += "\nset_option format.width 120\n"
    code += "".join(f"#check {n}\n#print axioms {n}\n" for n in names)
    out = run(*cmd, "env", "lean", "--stdin", stdin=code)
    require("warning:" not in out and "sorryAx" not in out, "Lean audit emitted a warning")
    found = {n: {ax.strip() for ax in s.split(",")} for n,s in
             re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out)}
    for n in re.findall(r"'([^']+)' does not depend on any axioms", out):
        found[n] = set()
    require(found.keys() == names.keys(), "axiom inventory mismatch: "+str(found.keys() ^ names.keys()))
    extra = {n:axs-STANDARD for n,axs in found.items() if axs-STANDARD}
    require(extra == ({} if kernel else ALLOWED), "unexpected compiled/other axioms: "+str(extra))
    for n in ("strict_polya_from_checks","disk_estimate","frame_area","twelfth_lower",
              "outer_example","weak_form_energy","stable_exception"):
        require("SF."+n in found and "SF."+n not in extra, n)
    report = (f"{len(found)} public theorems checked. {len(found)-len(extra)} use at most "
              f"propext, Classical.choice, Quot.sound. {len(extra)} use compiled decisions.")
    print(report, flush=True)
    prefix = "core-" if kernel else ""
    write(record, prefix+"axioms.log", out)
    catalog = {n: {"module":"SquareFrame."+names[n], "axioms":sorted(axes)}
               for n, axes in sorted(found.items())}
    write(record, prefix+"theorems.json", json.dumps(catalog, indent=2, ensure_ascii=False))
    return report


def main():
    ap = ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--arithmetic-only", action="store_true", help="no Lean required")
    mode.add_argument("--kernel-only", action="store_true",
                      help="leave the three large tests explicit, omit all compiled decisions")
    ap.add_argument("--replay", action="store_true", help="also run leanchecker for the full library")
    ap.add_argument("--record", action="store_true", help="refresh evidence under records/")
    ap.add_argument("--hashes", action="store_true", help="check the supplied manifest first")
    ap.add_argument("--lake", default="lake")
    ap.add_argument("--packages-dir", type=Path, help="offline checkouts matching lake-manifest.json")
    opts = ap.parse_args()
    require(sys.version_info >= (3,10), "Python 3.10+ required")
    if opts.replay and (opts.arithmetic_only or opts.kernel_only):
        ap.error("use --replay with a full build")
    if opts.hashes:
        hashes()
    if not opts.kernel_only:
        arithmetic(opts.record)
    if opts.arithmetic_only:
        print("PASS: arithmetic only. No Lean proof was checked.")
        return
    names, modules = selected_sources(opts.kernel_only)
    with TemporaryDirectory(prefix="square-frame-") as tmp:
        lake = lake_command(opts, tmp)
        version = run(*lake, "env", "lean", "--version")
        require("version "+TOOLCHAIN+"," in version, version)
        print(version, flush=True)
        targets = ["SquareFrame.Margin", "SquareFrame.Boundary"] if opts.kernel_only else ["SquareFrame"]
        print("Building", *targets, flush=True)
        run(*lake, "build", *targets, echo=True)
        for name in (["Kernel"] if opts.kernel_only else ["Kernel","Full"]):
            output = run(*lake, "env", "lean", "tests/"+name+".lean", echo=True)
            require("warning:" not in output and "sorryAx" not in output, name)
        report = audit(lake, names, opts.kernel_only, opts.record)
        if opts.replay:
            print("Replaying local declarations in leanchecker", flush=True)
            log = run(*lake, "env", "leanchecker", "-v", "SquareFrame", threads=1, echo=True)
            covered = set(re.findall(r"^replaying (\S+)$", log, re.M))
            expected = {"SquareFrame"} | {"SquareFrame."+mod for mod in modules}
            require(covered == expected, "replay coverage: "+str(expected ^ covered))
            write(opts.record, "replay.log", "\n".join(sorted(log.splitlines()))+"\nExit 0")
        if not opts.kernel_only:
            write(opts.record, "build.log", version+"\n"+run(opts.lake, "--version")+
                  "\nPython "+sys.version.split()[0]+"\n"+
                  "\n".join(f"{p['name']} {p['rev']}" for p in LOCK["packages"])+
                  f"\n{len(modules)} modules + root built. Both statement tests passed.\n"+report)
    print("PASS. The concrete PDE realization is proved in the written argument.")
    if opts.kernel_only:
        print("The three large Boolean evaluations were left as explicit hypotheses.")


if __name__ == "__main__":
    main()
