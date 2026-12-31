"""Offline cross-checks against unmodified OEIS b-files. Python 3.9+.
Use python crosscheck.py PATH_TO_THE_SEVEN_B_FILES. The optional numbers
and ordinary computations here are not premises of the Lean theorems.
"""
import hashlib
from pathlib import Path
import sys


def table(directory, name):
    source = directory / f"b{name}.txt"
    raw = source.read_bytes()
    rows = {}
    for line in raw.decode("utf-8-sig").splitlines():
        fields = line.split("#")[0].split()
        if not fields:
            continue
        i, x = map(int, fields)
        if i in rows:
            raise ValueError(f"Repeated index in {source.name}: {i}")
        rows[i] = x
    print(f"A{name} {len(rows)} rows, SHA-256 {hashlib.sha256(raw).hexdigest()}", flush=True)
    return rows


def check(lhs, rhs, msg):
    if lhs != rhs:
        raise ValueError(f"{msg}: got {lhs!r}, expected {rhs!r}")


def fork_word(w):
    """Independent route A082356 followed by reflection A057163.
    Read each pair of the shifted Dyck word as left/right child flags
    in preorder. Rebuild the mirror, bottom up. No tree recursion or
    tests on the root of A123496 are used here.
    """
    if not w:
        return b""
    flags = w[1:] + b"0"
    stack = []
    for i in range(len(flags) - 2, -1, -2):
        left = stack.pop() if flags[i] == 49 else b""
        right = stack.pop() if flags[i+1] == 49 else b""
        stack.append(b"1" + right + b"0" + left)
    check(len(stack), 1, "invalid pair sequence")
    return stack[0]


def ranks(path):
    nums = table(path, "014486")
    degrees = table(path, "082358")
    steps = table(path, "122237")
    rank = {x: i for i, x in nums.items()}
    check(set(nums), set(range(23714)), "A014486 coverage")
    check(set(degrees), set(range(23714)), "A082358 coverage")
    check(set(steps), set(range(58)), "A122237 coverage")
    for i, x in nums.items():
        w = b"" if x == 0 else f"{x:b}".encode("ascii")
        v = fork_word(w)
        check(rank[int(v or b"0", 2)], degrees[i], f"A082358({i})")
        if i in steps:
            check(rank[int(b"1" + v + b"0", 2)], steps[i], f"A122237({i})")
    print("PASS all 23714 permutation ranks and 58 iteration ranks", flush=True)


def orbit(path, code_id, height_id, seed, code_size, end):
    codes = table(path, code_id)
    values = table(path, height_id)
    check(set(codes), set(range(1, code_size+1)), f"A{code_id} coverage")
    check(set(values), set(range(1, 10001)), f"A{height_id} coverage")
    check(codes[1], seed, "seed")
    w = f"{seed:b}".encode("ascii")
    last_mismatch = 0
    for n in range(1, 10001):
        if n > 1:
            w = b"1" + fork_word(w) + b"0"
        check(len(w), 2*n+4, f"length at {n}")
        if n in codes:
            check(int(w, 2), codes[n], f"A{code_id}({n})")
        mid = n + 2
        h = 2*w.count(b"0", mid) - mid
        check(h, values[n], f"A{height_id}({n})")
        check(h == 1, n % 2 == 1, f"odd at {n}")
        if h != (1 if n % 2 else 2 if n % 4 == end % 4 else 4):
            last_mismatch = n
    check(last_mismatch, end, "last exception in the tables")
    check(max(n for n in range(1, 9997) if values[n] != values[n+4]), end, "period 4")
    print(f"PASS A{code_id} all {code_size} codes and A{height_id} all 10000 heights,"
          f" last failure of period 4 at n={end}", flush=True)


if __name__ == "__main__":
    folder = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(".work")
    ranks(folder)
    orbit(folder, "122242", "402822", 42, 1650, 664)
    orbit(folder, "122245", "402823", 44, 1024, 650)
