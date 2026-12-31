# Lean proofs for OEIS A403338, A403080, A402822 and A402823

Four OEIS sequences in three Lean 4.36.0 projects, with mathematical explanations in Chinese. The two Dyck path proofs share a single file and use only Lean's standard library. The other two projects use Mathlib v4.36.0.

| OEIS | Result | Proof and verification |
| --- | --- | --- |
| [A403338](https://oeis.org/A403338) | The greatest common divisor of all coefficients with positive index is **144**. The constant term is 1. | [Proof](A403338/A403338.lean) · [Generalization](A403338/A403338/General.lean) · [Audit](A403338/Audit.lean) · [Log](A403338/VERIFICATION.txt) |
| [A403080](https://oeis.org/A403080) | On the $2n \times 2n$ grid, at most $2n(n-1)$ diagonal edges occur in a perfect matching. The number attaining this maximum is $(n!)^2$ for even $n$ and $(n-1)!(n+1)!$ for odd $n$. | [Proof](A403080/A403080.lean) · [Single file](A403080/A403080Standalone.lean) · [Audit](A403080/Audit.lean) · [Log](A403080/VERIFICATION.txt) |
| [A402822](https://oeis.org/A402822) | The midpoint height equals 1 exactly at odd indices. The repeating block **1, 4, 1, 2** starts at index **665**, with least period 4. | [Theorem](A402822-A402823/OEIS.lean#L28) · [Single file](A402822-A402823/DyckMidpoints.lean) · [Log](A402822-A402823/SINGLE.txt) |
| [A402823](https://oeis.org/A402823) | The same block starts at index **651**, with least period 4. Again the height equals 1 exactly at odd indices. | [Theorem](A402822-A402823/OEIS.lean#L39) · [Single file](A402822-A402823/DyckMidpoints.lean) · [Log](A402822-A402823/SINGLE.txt) |

## What to check

- **A403338**. Start with `A403338.original_sharp` for the original generating series. The theorem `A403338.family_sharp` gives the exact common divisors for every positive even exponent. [中文证明与推广](A403338/README.md)
- **A403080**. The theorem `A403080.original_statement` spells out the grid and counting rule. The equivalent formulation `A403080.Edges.conjecture_edges` counts sets of undirected edges. Both include the empty grid. [中文证明与双射构造](A403080/README.md)
- **A402822 and A402823**. `Midpoint.answer_822` and `Midpoint.answer_823` use the original OEIS index maps. Each classifies every pair of starting index and positive period. The starting index must be at least the threshold in the table and the period must be divisible by 4. [中文证明与编号对应](A402822-A402823/README.md) · [Prior work](A402822-A402823/SEARCH.md) · [Audit](A402822-A402823/Audit.lean)

## Reproduce the proofs

### A402822 and A402823

Run these commands from the repository root with Lean 4.36.0 installed. The single file checks both results.

```sh
cd A402822-A402823
lean DyckMidpoints.lean
```

For the modular version, run `lake build` and `lake env lean -DwarningAsError=true Audit.lean` in the same directory. The [verification log](A402822-A402823/VERIFICATION.txt) covers 37 declarations. Use `python standalone.py --check` to verify that the single file agrees with the modules. The [OEIS table comparisons](A402822-A402823/TABLES.txt) are separate from the proofs.

### A403338 and A403080

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, enter **one** directory with `cd A403338` or `cd A403080` and run the following commands. The first build needs internet access.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The audits for A403338 and A403080 cover 18 and 31 results, respectively.

### Verification for all projects

The reported dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound`. The proofs use no `sorry`, extra axioms or `native_decide`.

With Python 3.9 or later, `python verify.py` rebuilds the modules in a temporary directory and checks the axiom reports. The optional command `python verify.py --independent` also needs `leanexport`, `leanchecker`, `lean4lean`, and `con-leche` on the executable search path. The logs above include the source hashes and replay results.

## Sources and citation

Karan Sharma recorded the divisibility observation for A403338. Dawid Ryłko posed the counting conjecture for A403080. A [written proof of the counting formula](https://github.com/aarushvan/math-conjectures/blob/65a9d801757b17e89230ab6490058fb706163e71/13-oeis-a403080-diagonal-grid/PROOF.md) is also available in `aarushvan/math-conjectures`. See the search notes for [A403338](A403338/SEARCH.md) and [A403080](A403080/SEARCH.md) for the precise scope of the checks.

Antti Karttunen posed the midpoint height questions in A402822 and A402823. The proof draws on earlier central-bit results, particularly [@bufoproover's recurring tree shape for A179777](https://github.com/lefttosolve2/open-math-agents/blob/af3a06eb8f866b4cd196f74c8df665bc82570998/proofs/oeis-a179777.lean). See [the source notes](A402822-A402823/SEARCH.md) for the relationship to these results and other prior work.

These AI-assisted formalizations make no claim of priority. To cite a result, use [CITATION.cff](CITATION.cff) and include the theorem name and commit hash. The project notes credit the original OEIS entries and their authors.

## 中文导读

本仓库收录四条 OEIS 序列的 Lean 证明。[A403338](A403338/README.md) 给出正次项最大公约数 144 并推广到一般正偶数指数。[A403080](A403080/README.md) 确定完美匹配中的斜边上限并计算达到上限的匹配数。

[A402822 与 A402823](A402822-A402823/README.md) 共用一套 Dyck 路径证明。两条序列都恰好在奇数下标取值 1，最早分别从第 665 项和第 651 项起循环 1、4、1、2。所有可行的正周期都是 4 的倍数。下载[单文件版](A402822-A402823/DyckMidpoints.lean)，用 Lean 4.36.0 即可直接复核这两题。引用时请注明题号、定理名和提交哈希，并参考[相关先前工作](A402822-A402823/SEARCH.md)。
