"""Fresh Lean build and axiom audit for A403080. Python 3.9+, standard library only."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
VERSION = "4.36.0"
SOURCES = (
    "A403080/Geometry", "A403080/Lines", "A403080/Counting", "A403080/Blocks",
    "A403080/Fill", "A403080/Construction", "A403080/Bijection", "A403080/Product",
    "A403080/Grid", "A403080", "A403080/Edges", "A403080/Examples", "Audit",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, *, output=None):
    result = subprocess.run(
        args, cwd=ROOT, stdout=subprocess.PIPE if output is None else output,
        stderr=subprocess.PIPE, check=False,
    )
    message = (result.stdout or b"").decode("utf-8", "replace")
    error = result.stderr.decode("utf-8", "replace")
    if message:
        print(message.rstrip())
    if error:
        print(error.rstrip())
    if result.returncode:
        raise SystemExit(f"Failed: {args[0]} (exit {result.returncode})")
    return message + error


def audit_log(report, targets):
    records = re.findall(
        r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report, re.MULTILINE
    )
    if len(records) != len(targets) or {name for name, _ in records} != set(targets):
        raise SystemExit("Axiom report does not match the requested theorem list.")
    for name, raw in records:
        extra = {a.strip() for a in raw.split(",") if a.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected dependency for {name}: {extra}")
    print(f"PASS  {len(records)} axiom reports. Only standard Lean axioms used.")


def check(build, independent):
    os.environ["LEAN_PATH"] = os.pathsep.join(
        x for x in [str(build), os.environ.get("LEAN_PATH", "")] if x
    )
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    version = run(["lean", "--version"])
    if f"version {VERSION}," not in version:
        raise SystemExit(f"Use the pinned Lean version {VERSION}.")
    report = ""
    for module in SOURCES:
        src = ROOT / (module + ".lean")
        obj = build / (module + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {module}.lean  SHA-256 {hashlib.sha256(src.read_bytes()).hexdigest()}")
        report = run(["lean", "-s", "65536", "-DwarningAsError=true",
                      "-o", str(obj), module + ".lean"])
        if not obj.is_file():
            raise SystemExit(f"Missing compiled output for {module}.")
    targets = re.findall(r"^#print axioms (A403080\.[a-zA-Z0-9_.]+)$",
                         (ROOT / "Audit.lean").read_text(encoding="utf-8"), re.MULTILINE)
    required = {"A403080." + s for s in
                ("maximum", "conjecture", "original_statement", "classification",
                 "Edges.conjecture_edges", "check_rows")}
    if len(set(targets)) != 31 or not required.issubset(targets):
        raise SystemExit("Incomplete axiom checklist.")
    audit_log(report, targets)
    if not independent:
        return

    for exe in ("leanexport", "leanchecker", "lean4lean", "con-leche"):
        if not shutil.which(exe):
            raise SystemExit(f"Missing checker {exe}. Omit --independent for a Lean-only run.")
    file = build / "proof.ndjson"
    print("Exporting proof terms and their transitive dependencies.")
    with file.open("wb") as dest:
        run(["leanexport", "Audit", "--", *targets], output=dest)
    digest = hashlib.sha256()
    with file.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            digest.update(chunk)
    print(f"Export  {file.stat().st_size} bytes  SHA-256 {digest.hexdigest()}")
    checks = [
        (["leanchecker", "--from-export"], r"Lean default kernel accepts the solution"),
        (["lean4lean", "--import"], r"checked [1-9]\d* declarations"),
        (["con-leche", "--verified", "--jobs=4"], r"accepted [1-9]\d* declarations \(--verified\)"),
    ]
    for args, pattern in checks:
        print("Running " + " ".join(args))
        log = run([*args, str(file)])
        if not re.search(pattern, log):
            raise SystemExit(f"No acceptance message from {args[0]}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true",
                        help="also replay the exported proof in three checkers")
    parser.add_argument("--tools", type=Path, help="optional local toolchain/cache directory")
    parser.add_argument("--lake", action="store_true", help="use the current Lake environment")
    args = parser.parse_args()
    # A local hint is outside the distributable sources. A fresh checkout uses Lake.
    hint = ROOT / ".lake" / "tools-root.txt"
    tools = args.tools
    if tools is None and hint.is_file():
        tools = Path(hint.read_text(encoding="utf-8-sig").strip())
    tools = (tools or ROOT / ".tools").resolve()
    binary = tools / f"lean-{VERSION}-windows" / "bin"
    mathlib = tools / f"mathlib4-{VERSION}" / ".lake"
    if not args.lake and (binary / "lean.exe").is_file() and (mathlib / "build").is_dir():
        os.environ["PATH"] = str(binary) + os.pathsep + os.environ["PATH"]
        libs = [mathlib / "build/lib/lean"]
        libs += [p / ".lake/build/lib/lean" for p in sorted((mathlib / "packages").iterdir())]
        os.environ["LEAN_PATH"] = os.pathsep.join(str(p) for p in libs if p.is_dir())
    elif not args.lake:
        if not shutil.which("lake"):
            raise SystemExit("No Lean toolchain found. See README.md.")
        cmd = ["lake", "env", sys.executable, str(ROOT / "verify.py"), "--lake"]
        if args.independent:
            cmd.append("--independent")
        raise SystemExit(subprocess.call(cmd, cwd=ROOT))
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="verify-", dir=ROOT / ".lake") as directory:
        check(Path(directory), args.independent)
    print("PASS  All requested checks completed.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    main()
