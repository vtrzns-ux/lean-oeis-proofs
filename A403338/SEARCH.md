# 题目来源与查重范围

2026 年 12 月 12 日至 13 日（北京时间），按 OEIS 编号、数列初值和生成函数检索。**在下述范围内没有找到关于 A403338 的 144 整除性或最大公约数的现成证明。** 已知恒等式可能隐含这一结论，搜索也可能漏掉采用其他表述的文献或代码，因此不能据此认定首证。

发布前又用 GitHub 代码搜索核对了 `A403338 Lean`、`A403338 OEIS`、`A403338 Ramanujan`、`A403338 pentagonal`、`A403338 import Mathlib` 及两项初值的绝对值。在返回的结果中未识别出本题的证明。普通文本、十六进制串和长整数中的同名片段已排除。

## 原题

[OEIS A403338](https://oeis.org/A403338) 由 Karan Sharma 于 2026 年 12 月 8 日提交。我从 [OEIS 官方 GitHub 快照](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403338.seq#L2-L13) 对照了定义、前 17 项和整除性记录。条目第 9 版以经验观察的形式记录了正次项能被 144 整除，已检验至 10000。这里研究的是这条数值观察。原始级数与 Eisenstein 级数的关系已有[专门文献](https://doi.org/10.1007/b13290_15)，证明不需要调用这一关系。

## 检索方式

- 网页与文献检索使用 `A403338`、`OeisA403338`、`oeis-a403338`，组合 Ramanujan、Eisenstein、pentagonal、144、gcd、congruence、Lean 等词。也检索了初值绝对值 `244140624`、`14085427824` 以及公式系数对 `10395 / 103950`、`221760 / 196020`。
- 对以下五个 GitHub 仓库读取指定提交的完整文件名清单，按题号和相关名称检查。再对表中列明的源码、题面和索引文本检索题号与数字特征。没有运行仓库中的证明或脚本。

| 仓库与提交 | 内容检索的范围 | 文件数 |
|---|---|---:|
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9bc65daced6ad17f08f3fada894af359ce75c38b) | OEIS 目录、RamanujanTau、README | 377 |
| [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/tree/53189d532e68ad33a8abef2d578c4a86d452d0b6) | OEIS 问题索引、模形式及双向递推相关 Lean 文件、README | 477 |
| [VictorLiwentao/lean-oeis-proofs](https://github.com/VictorLiwentao/lean-oeis-proofs/tree/e0e499973c3398f08ed91b39618f1948fe1804a5) | LeanOeisProofs 下的证明和 README | 339 |
| [Eppie/oeis-proofs](https://github.com/Eppie/oeis-proofs/tree/feafd9b033ee5f4391b001d3dfd4d706b6ddf0ba) | Lean 源码和 Markdown 文件 | 46 |
| [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e) | README 索引 | 1 |

总计检查了 1,240 份选定文本。此为定向查重，未覆盖 GitHub 所有仓库或每个仓库的所有文件内容。形式化依赖来自 Lean 4.36.0 和 [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)，其中直接用到了 Mathlib 的欧拉五边形数定理，推广还用到了指数提升引理。

## 同系列条目

相同生成函数换用其他正偶次幂时，以下条目也给出了整除性。将对应的 $m$ 代入本项目的通式，所得最大公约数都与条目记载的整除数一致。表中只把 A403338 第 9 版标注的经验观察作为待证题目。

| OEIS 条目 | 分子中的幂次 $2m$ | 条目记载的整除数 | 通式给出的最大公约数 |
|---|---:|---:|---:|
| [A403129](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403129.seq#L5-L8) | 4 | 48 | 48 |
| [A403197](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403197.seq#L5-L8) | 6 | 72 | 72 |
| [A403337](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403337.seq#L5-L8) | 10 | 24 | 24 |
| [A403338](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403338.seq#L5-L8) | 12 | 144 | 144 |
| [A403396](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403396.seq#L5-L8) | 14 | 24 | 24 |

其中 A403396 也写出了 $(6k+1)^2=1+24r_k$ 这个恒等式，并用它推导级数的递推关系。本文用它来研究公因子。
