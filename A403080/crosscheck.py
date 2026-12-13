"""Independent small-board cross-check. No Lean or third-party packages required.

Scan the board a vertex at a time. The current mask says which vertices
starting here are occupied by edges from earlier vertices. Equal masks admit
exactly the same continuations, so it suffices to keep the largest diagonal
count per mask and the number of ways to attain it. No line decomposition
or preassigned extremal count is used by maximum_and_count.
"""
from math import factorial


def maximum_and_count(n):
    side = 2 * n
    dp = {0: (0, 1)}
    for v in range(side * side):
        row, col = divmod(v, side)
        moves = []
        if col + 1 < side:
            moves.append((1, 0))
        if row + 1 < side:
            moves.append((side, 0))
            if col + 1 < side:
                moves.append((side + 1, 1))
        out = {}

        def add(mask, score, ways):
            previous, num = out.get(mask, (-1, 0))
            if score > previous:
                out[mask] = (score, ways)
            elif score == previous:
                out[mask] = (score, num + ways)

        for mask, (score, ways) in dp.items():
            if mask & 1:
                add(mask >> 1, score, ways)
                continue
            for offset, diagonal in moves:
                bit = 1 << offset
                if not (mask & bit):
                    add((mask | bit) >> 1, score + diagonal, ways)
        dp = out
    return dp[0]


if __name__ == "__main__":
    print(" n   board   maximum  number_of_matchings")
    for n in range(7):
        best, count = maximum_and_count(n)
        print(f"{n:2}   {2*n:2}x{2*n:<2}   {best:5}    {count}")
        expected = factorial(n - n % 2) * factorial(n + n % 2)
        if best != 2*n*(n-1) or count != expected:
            raise SystemExit(f"mismatch at n={n}")
    print("PASS  n=0,...,6. Finite consistency check only.")
