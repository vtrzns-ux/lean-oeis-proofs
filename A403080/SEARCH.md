# A403080 的题面和查重记录

**补充检索，2026 年 12 月 13 日（北京时间）。** GitHub 上已经有[同题文字证明](https://github.com/aarushvan/math-conjectures/blob/65a9d801757b17e89230ab6490058fb706163e71/13-oeis-a403080-diagonal-grid/PROOF.md)。仓库 `aarushvan/math-conjectures` 的[第 13 个项目](https://github.com/aarushvan/math-conjectures/blob/65a9d801757b17e89230ab6490058fb706163e71/13-oeis-a403080-diagonal-grid/README.md)给出了对所有正整数 $n$ 的双射证明，并列出 Python 核对脚本。两份论证都用到斜线分组和局部计数。此处提供 Lean 4 形式化，涵盖 $n=0$，并给出与无向边集计数等价的定理。本文不主张首证或首次形式化。

初次检索的仓库范围见下表。完成本项目的 Lean 证明后，用 GitHub 代码搜索补查 `A403080 OEIS`、`A403080 theorem` 和 `A403080 import Mathlib` 时找到了上述文字证明。所查结果中未找到对应的完整 Lean 源文件。检索范围不涵盖所有分支和未公开的工作。

## 原始资料

1. [OEIS 第 9 版的第 5 至 13 行](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403080.seq#L5-L13) 给出了具体棋盘、横竖边及唯一允许的对角方向。第 13 行将末项公式标为猜想，记录的检验范围为 $n\le 10$。提交者是 Dawid Ryłko，提交日期是 2026 年 12 月 2 日。
2. [作者的题目说明](https://github.com/dawidrylko/lattice-dimers/blob/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286/oeis/A403080/README.md#L27-L41) 区分了已证明的斜边数量上界与经数值检验的阶乘计数。表格还提示，在取到上界时可以尝试利用被迫的连接关系，将计数分成独立因子。本文沿这个方向完成斜线分组、每组位置双射、反向构造和乘积求值。
3. [作者的研究笔记](https://github.com/dawidrylko/lattice-dimers/blob/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286/notes/triangular-lattice/04-rectangles-by-diagonal-pieces.md#L253-L261) 对该计数列出的待办是给出极值配对的分类。[同一仓库的 A401673.lean](https://github.com/dawidrylko/lattice-dimers/blob/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286/research/king-entropy/formal/A401673.lean) 处理另一种棋盘问题，允许两种对角方向。A403080 只允许其中一个方向。
4. 从[作者的 b 文件](https://github.com/dawidrylko/lattice-dimers/blob/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286/oeis/A403080/b403080.txt) 的 341 个数中，按第 $n$ 行有 $n(n-1)+1$ 项取出行末。索引为 0、1、4、11、24、45、76、119、176、249、340。在 [Examples.lean](A403080/Examples.lean) 中用定理计算这 11 个值，全部相符。题面和数值来源按 [OEIS 许可](https://github.com/oeis/oeisdata#license) 署名。

## 检索范围

网页检索用过 `A403080`、`OeisA403080`、`oeis-a403080`、`A401988`，并组合作者姓名、diagonal pieces、triangular lattice、perfect matchings、maximum、factorial、Lean、proof 等词。也针对 GitHub、Left to Solve、MathOverflow 和 arXiv 作了定向检索。

下表为从 GitHub 读取的七个公开仓库快照。逐仓库读取完整文件名清单，按题号和相关名称检索。再在选定的源码、题面或索引中检索题号、初值对和题目关键词。这里只执行了本项目的检索程序，没有运行这些仓库自带的代码。

| 仓库和锁定提交 | 文本查重范围 | 文件名数 | 所选文本数 |
|---|---|---:|---:|
| [dawidrylko/lattice-dimers](https://github.com/dawidrylko/lattice-dimers/tree/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286) | 所有 Markdown 与 Lean 文件，以及 A403080 题面文本 | 1,615 | 84 |
| [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/03b7b8edbf2a7be48432cf9d90d8a0984c36654a) | README 和外部解答的 OEIS 索引 | 147,369 | 2 |
| [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/tree/af385edb96cd8ed2ec2002737cbf1562bb2920b4) | OEIS 问题目录与铺砖、匹配相关 Lean 文件、README | 109,538 | 544 |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9bc65daced6ad17f08f3fada894af359ce75c38b) | OEIS 目录、匹配相关文件和 README | 2,467 | 383 |
| [VictorLiwentao/lean-oeis-proofs](https://github.com/VictorLiwentao/lean-oeis-proofs/tree/e0e499973c3398f08ed91b39618f1948fe1804a5) | 所有 Lean 与 Markdown 文件 | 399 | 392 |
| [Eppie/oeis-proofs](https://github.com/Eppie/oeis-proofs/tree/feafd9b033ee5f4391b001d3dfd4d706b6ddf0ba) | 所有 Lean 与 Markdown 文件 | 100 | 46 |
| [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/960897cf1322db3869204a7c1c54eba907d49099) | README 与一份完美匹配相关定义 | 21,828 | 2 |

共检索 283,316 条文件名及 1,453 份所选文本。命中主要来自作者自己的条目和相关研究笔记。此范围未覆盖所有公开仓库、未合并的拉取请求、其他分支及未公开研究。数学验证与首证归属是两个独立问题。
