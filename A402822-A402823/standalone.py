"""Reproduce the one-file version. Pass --check to compare without writing."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "DyckMidpoints.lean"
SECTIONS = (
    "Midpoint/Tree", "Midpoint/Balance", "Midpoint/Return", "Midpoint/Entry",
    "Midpoint/Binary", "Midpoint/Decode", "Midpoint/Rank", "Midpoint/Dyck",
    "Midpoint/Maps", "A402822", "OEIS", "Audit",
)
START = """module
public import Std

/-!
# OEIS A402822 and A402823 — eventual periods of midpoint heights

Lean 4.36.0. Run with: lean DyckMidpoints.lean
The two final answers are Midpoint.answer_822 and Midpoint.answer_823.
The periods are exactly the positive multiples of 4, starting at any
index at least 665 and 651, respectively. Both tails start 1,4,1,2.
No external tables or user axioms are required.

Sources: https://oeis.org/A402822 and https://oeis.org/A402823.
The recurring tree shape was inspired by prior central-bit work,
in particular @bufoproover's A179777 proof (special_step) at
https://github.com/lefttosolve2/open-math-agents/blob/af3a06eb8f866b4cd196f74c8df665bc82570998/proofs/oeis-a179777.lean
The accompanying project includes detailed attribution in SEARCH.md.
-/

@[expose] public section
"""


def collect():
    sections = [START.rstrip()]
    available = {"Std"}
    for module in SECTIONS:
        text = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
        body = []
        for line in text.splitlines():
            if line in ("module", "@[expose] public section"):
                continue
            if line.startswith(("public import ", "import ")):
                if line.split()[-1] not in available:
                    raise ValueError(f"Forward import in {module}: {line}")
                continue
            body.append(line)
        available.add(module.replace("/", "."))
        sections.append("-- " + module + ".lean\n\n" + "\n".join(body).strip())
    return ("\n\n".join(sections) + "\n").encode("utf-8")


if __name__ == "__main__":
    data = collect()
    if sys.argv[1:] == ["--check"]:
        if OUT.read_bytes() != data:
            raise SystemExit("Standalone file differs from sources.")
        print("PASS  The standalone file matches all project sources.")
    elif not sys.argv[1:]:
        OUT.write_bytes(data)
        print("Created", OUT.name)
    else:
        raise SystemExit("Usage: python standalone.py [--check]")
