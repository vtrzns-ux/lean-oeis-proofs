# Lean proofs for OEIS A403338 and A403080

Two self-contained Lean 4 projects with mathematical explanations in Chinese. Both use Lean 4.36.0 and Mathlib v4.36.0. Each directory has its own Lake configuration.

| OEIS | Result | Proof and verification |
| --- | --- | --- |
| [A403338](https://oeis.org/A403338) | The greatest common divisor of all coefficients with positive index is **144**. The constant term is 1. | [Proof](A403338/A403338.lean) · [Generalization](A403338/A403338/General.lean) · [Audit](A403338/Audit.lean) · [Log](A403338/VERIFICATION.txt) |
| [A403080](https://oeis.org/A403080) | On the $2n \times 2n$ grid, at most $2n(n-1)$ diagonal edges occur in a perfect matching. The number attaining this maximum is $(n!)^2$ for even $n$ and $(n-1)!(n+1)!$ for odd $n$. | [Proof](A403080/A403080.lean) · [Single file](A403080/A403080Standalone.lean) · [Audit](A403080/Audit.lean) · [Log](A403080/VERIFICATION.txt) |

## What to check

- **A403338**. Start with `A403338.original_sharp` for the original generating series. The theorem `A403338.family_sharp` gives the exact common divisors for every positive even exponent. [中文证明与推广](A403338/README.md)
- **A403080**. The theorem `A403080.original_statement` spells out the grid and counting rule. The equivalent formulation `A403080.Edges.conjecture_edges` counts sets of undirected edges. Both include the empty grid. [中文证明与双射构造](A403080/README.md)

## Reproduce either proof

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, enter **one** directory with `cd A403338` or `cd A403080` and run the following commands. The first build needs internet access.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The audits print the statements and axiom dependencies of 18 and 31 results, respectively. The reported dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound`. Neither proof uses `sorry`, extra axioms or `native_decide`.

With Python 3.9 or later, `python verify.py` rebuilds the modules in a temporary directory and checks the axiom reports. The optional command `python verify.py --independent` also needs `leanexport`, `leanchecker`, `lean4lean`, and `con-leche` on the executable search path. The logs above include the source hashes and replay results.

## Sources and citation

Karan Sharma recorded the divisibility observation for A403338. Dawid Ryłko posed the counting conjecture for A403080. A [written proof of the counting formula](https://github.com/aarushvan/math-conjectures/blob/65a9d801757b17e89230ab6490058fb706163e71/13-oeis-a403080-diagonal-grid/PROOF.md) is also available in `aarushvan/math-conjectures`. See the search notes for [A403338](A403338/SEARCH.md) and [A403080](A403080/SEARCH.md) for the precise scope of the checks.

These AI-assisted formalizations make no claim of priority. To cite a result, use [CITATION.cff](CITATION.cff) and include the theorem name and commit hash. The project notes credit the original OEIS entries and their authors.

## 中文导读

本仓库只收录两题。第一题证明所有正次项的最大公约数恰为 144，并推广到一般正偶数指数。第二题证明斜边数的上限，并精确计算达到上限的完美匹配数。每个目录可单独编译，点击上方的中文证明可查看数学推导。引用时请注明题号、定理名和所用提交的哈希值。
