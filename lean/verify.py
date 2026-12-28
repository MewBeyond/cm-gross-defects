"""Check all sources with one Lean worker, then replay against libraries alone.

Provide LEAN_PATH with the library object roots and optionally LEAN_BIN.
No project object directory is reused. The script does not update the reference log.
"""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|axioms_decl|unsafe|partial|implemented_by|native_decide|sorryAx"
    r"|extern|run_tac|elab|macro|syntax|opaque)\b|set_option\s+(?:debug|allow)\."
)
DECL = re.compile(r"^(?:@\[[^\]]+\]\s+)?(?:theorem|lemma)\s+([^\s({\[]+)")
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}


def check(test, message):
    if not test:
        raise RuntimeError(message)


def modules():
    """Return the entire dependency closure in topological order."""
    sources = {"Gross." + f.stem: f for f in (BASE/"Gross").glob("*.lean")}
    sources["Article"] = BASE/"Article.lean"
    out = {}
    pending = set()

    def visit(m):
        if m in out:
            return
        check(m in sources and m not in pending, "bad local import " + m)
        pending.add(m)
        source = sources[m].read_text(encoding="utf8")
        for dep in re.findall("^import (.+)$", source, re.M):
            if not dep.startswith("Mathlib."):
                visit(dep)
        out[m] = sources[m]
        pending.remove(m)

    visit("Article")
    check(out.keys() == sources.keys(), "unreachable module")
    return out


def statements(files):
    names = []
    for f in files.values():
        path = []
        for line in f.read_text(encoding="utf8").splitlines():
            if line.startswith("namespace "):
                path.append(line.split()[1])
            if line.startswith("end ") and path and line.split()[1] == path[-1]:
                path.pop()
            m = DECL.match(line)
            if m:
                names.append(".".join(path + [m[1]]))
    check(len(names) == len(set(names)) and names, "theorem inventory failure")
    return names


def check_file(names):
    text = "import Article\n\n"
    return text + "".join(f"#check {n}\n#print axioms {n}\n" for n in names)


def scan():
    files = modules()
    names = statements(files)
    check((BASE/"Check.lean").read_text(encoding="utf8") == check_file(names),
          "theorem coverage does not match Check.lean")
    paths = list(files.values()) + [BASE/"Replay.lean", BASE/"Check.lean"]
    sig = {}
    for path in paths:
        data = path.read_bytes()
        hit = FORBIDDEN.search(data.decode("utf8"))
        if hit:
            raise RuntimeError(f"forbidden token in {path.name} at {hit.start()}")
        sig[path] = hashlib.sha256(data).hexdigest()
    return files, names, sig


def resources():
    """On a shared Windows host, do not start a fourth Lean worker."""
    if os.name != "nt":
        return
    cmd = ("$n=@(Get-Process -Name lean -ErrorAction SilentlyContinue).Count;"
           "$m=(Get-CimInstance Win32_OperatingSystem -ErrorAction Stop).FreePhysicalMemory;"
           "Write-Output $n;Write-Output $m")
    while True:
        r = subprocess.check_output(["powershell.exe", "-NoProfile", "-NonInteractive",
                                     "-Command", cmd], creationflags=subprocess.CREATE_NO_WINDOW)
        n, mem = map(int, r.split())
        if n < 3 and mem >= 5*1024**2:
            return
        print("Waiting for a build slot", flush=True)
        time.sleep(66)


def foundations(report, names):
    # Lean identifiers themselves may end in apostrophes.
    checked = re.findall(r"^'(\S+)' (?:depends on axioms: \[([^\]\n]*)\]"
                         r"|does not depend on any axioms)$", report, flags=re.M)
    check([k for k, _ in checked] == names, "missing foundation entries")
    for name, deps in checked:
        check(not deps or set(deps.split(", ")) <= FOUNDATIONS, "unexpected foundation in "+name)


def proofs():
    files, names, sig = scan()
    lean = os.environ.get("LEAN_BIN") or shutil.which("lean")
    check(lean, "Lean executable not found")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1", NO_COLOR="1")
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    libraries = [p for p in paths if p.is_dir() and p != BASE]
    check(libraries and any((p/"Mathlib").is_dir() for p in libraries), "supply Mathlib in LEAN_PATH")
    for lib in libraries:
        check(not (lib/"Gross").exists() and not (lib/"Article.olean").exists(),
              "library path includes the project")
    with tempfile.TemporaryDirectory(prefix="gross-") as td:
        out = Path(td).resolve()
        (out/"Gross").mkdir()

        def call(*args, project=False):
            resources()
            env["LEAN_PATH"] = os.pathsep.join(map(str, ([out] if project else [])+libraries))
            r = subprocess.run([lean, "-j1", "--trust=0", "-DwarningAsError=true", *args],
                               env=env, cwd=BASE, encoding="utf8", stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            if r.returncode or re.search(r"(?i)\b(?:error|warning):", r.stdout):
                raise RuntimeError(r.stdout + "\nLean rejected " + str(args[0]))
            return r.stdout.rstrip() + "\n" if r.stdout else ""

        ver = call("--version")
        check(re.search(r"version 4\.24\.0\b", ver), "expected Lean 4.24.0")
        for mod, src in files.items():
            print("Checking", mod, flush=True)
            rel = src.relative_to(BASE)
            check(not call("-o", out/rel.with_suffix(".olean"), rel.as_posix(), project=True),
                  "unexpected compiler output in " + mod)
        report = call("Check.lean", project=True)
        foundations(report, names)
        replay = call("--run", "Replay.lean", td, *files)
        check(f"Replayed {len(files)} modules" in replay, "no replay confirmation")
        check(scan()[2] == sig, "sources changed during verification")
        return (f"Lean 4.24.0\nNamed theorem entries = {len(names)}\n"
                + replay + "\n" + report)


def main():
    report = proofs()
    expected = (BASE/"verify.log").read_text(encoding="utf8")
    check(report == expected, "verification succeeded but the reference transcript differs")
    print(report.partition("\n\n")[0])
    print("Transcript matched")


if __name__ == "__main__":
    main()
