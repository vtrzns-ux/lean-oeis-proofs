# 查重和复核记录

检索日期为 2026 年 12 月 31 日（UTC）。结论只覆盖当时可见并能找到的记录。没有据此判定全球首证。程序、草稿、形式化证明和期刊论文分别列出，便于读者判断。

## 题目来源

- Antti Karttunen 的 [A402822](https://oeis.org/A402822) 和 [A402823](https://oeis.org/A402823) 都明确提出了奇数项的观察和最终周期性问题。检索时对应修订为 2026 年 12 月 28 日的 [A402822 第 9 版](https://oeis.org/history?seq=A402822) 与 [A402823 第 10 版](https://oeis.org/history?seq=A402823)。可复查 OEIS 官方数据仓库的 [固定快照一](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A402/A402822.seq) 和 [固定快照二](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A402/A402823.seq)。
- [A402820](https://oeis.org/A402820) 从二进制数的低位开始统计，完整路径是 [A122242](https://oeis.org/A122242) 及 [A122245](https://oeis.org/A122245)。作者还维护 [A080069-etc-programs](https://github.com/karttu/A080069-etc-programs)。
- [A014486](https://oeis.org/A014486) 是二进制 Dyck 串的升序编号表。[A122241](https://oeis.org/A122241) 与 [A122244](https://oeis.org/A122244) 分别从编号 4、5 迭代 [A122237](https://oeis.org/A122237)。后者先做 [A082358](https://oeis.org/A082358)，再做 [A057548](https://oeis.org/A057548)。
- [A082358 的原始说明](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A082/A082358.seq) 指定 [A122201 的 FORK 递归](https://oeis.org/A122201) 作用于 [A123496](https://oeis.org/A123496)。[A074680](https://oeis.org/A074680) 说明如何在根部右旋或交换，[A069770](https://oeis.org/A069770) 说明交换左右分支。`Midpoint.root` 正是这三种非空情形，`fork_spec` 验证先改根、再递归到两个新分支。

## 已有证明与本项目的关系

检索 GitHub 仓库及 README、代码、提交记录、Issues 和 PR。检索词覆盖 `A402822`、`A402823`、`A402820`、`A122242`、`A122245`、`A122237`、`A082358`、`Dyck`、`height`、`midpoint`，并追查 A17977x 系列。直接查题号能看到数值实现，如 [jOEIS A402822](https://github.com/archmageirvine/joeis/blob/d866bad231e9688bbd34c78cfcc7ca29003073e1/src/irvine/oeis/a402/A402822.java) 和 [jOEIS A402823](https://github.com/archmageirvine/joeis/blob/d866bad231e9688bbd34c78cfcc7ca29003073e1/src/irvine/oeis/a402/A402823.java)。

**最接近的先前证明需要特别说明。** [A179771](https://oeis.org/A179771) 和 [A179776](https://oeis.org/A179776) 在上述路径的指定模 4 行，提取从右数的某个中心位。Open Math Agents 中有 [A179771 的证明](https://github.com/lefttosolve2/open-math-agents/blob/d7e44733b7b79bf8870dd5ebf72f10fe1b0f98fc/proofs/oeis-a179771.lean) 和 [A179776 的证明](https://github.com/lefttosolve2/open-math-agents/blob/92eea2dea1d18f59ed5886fe72b0899077d385a6/proofs/oeis-a179776.lean)，还有相关的 [A179772](https://github.com/lefttosolve2/open-math-agents/blob/141becd382adbbdf9b48c41b7da10c40465d8097/proofs/oeis-a179772.lean) 与 [A179777](https://github.com/lefttosolve2/open-math-agents/blob/af3a06eb8f866b4cd196f74c8df665bc82570998/proofs/oeis-a179777.lean)。题目之间的重复关系也见 [讨论一](https://github.com/lefttosolve2/open-math-agents/issues/323842) 和 [讨论二](https://github.com/lefttosolve2/open-math-agents/issues/266867)。

本项目阅读了上述相关工作。特别是 @bufoproover 的 [A179777 原始证明](https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a179777.lean) 中的 `special_step` 对本项目选择重复出现的树形有直接启发，原题的形式化陈述归 @Jakeybakeypants。这里将动力学拆成两个树族的交替，分别为两个种子在内核中验证入口。上述中心位结果与部分偶数行的结论实质相关。通过左、右块长度和末两位的引理，本项目证明所有行的完整高度规律，并给出全部可行起点及周期的充要条件。证明从本地定义重新建立，不导入他人仓库或假定中心位定理成立。

## 学术检索

- 在 [Crossref](https://api.crossref.org/works?query.bibliographic=A402822&rows=3) 和 [OpenAlex](https://api.openalex.org/works?search=A402823&per_page=3) 逐一查询 A402822、A402823、A122242、A122245、A179771、A179776 和 A082358。各编号直接检索在两个索引中均返回 0。这一点可能受新条目收录延迟影响。
- 继续按主题查找，包括 `Catalan automorphisms`、`Dyck paths`、`midpoint height`、`eventual periodicity` 与 Karttunen，检索 arXiv 全文，并在公开网页中限定 zbMATH、DOI、期刊网站、Zenodo 和 Palomar 等来源。相关记录包括 [Automorphisms on Catalan trees and bracketings](https://doi.org/10.1016/0095-8956%2880%2990045-3)、[A bijection on Dyck paths and its cycle structure](https://arxiv.org/abs/math/0611698)、[Involution h on Catalan structures](https://arxiv.org/abs/2607.06247)。其中第一项按书目信息核对，后两项看了 arXiv 摘要。第一篇 arXiv 论文研究保持大小的双射。这里每次迭代都多一对括号。现有检索未定位到直接给出这两条完整中点高度定理的论文或仓库。
- 上述信息不排除未被索引的文稿、不同命名的等价证明或后续更新。arXiv 是预印本平台，GitHub 是公开代码平台。本文没有经过期刊同行评审，也没有向 OEIS 提交。

## 与数表独立比对

[数表脚本](crosscheck.py) 按 [A082356](https://oeis.org/A082356) 的子节点标志对编码重建树，再用 [A057163](https://oeis.org/A057163) 对树作镜像。这个计算路径与 Lean 中直接使用 FORK 的实现不同。普通 Python 复算结果见 [TABLES.txt](TABLES.txt)，不参与形式证明。

若要重复数表核对，将下列七个公开文件以原文件名保存到同一目录，然后执行 `python crosscheck.py 目录名`。

| 用途 | 数表 | 实际核对范围 |
| --- | --- | --- |
| 卡特兰编号和置换 | [b014486.txt](https://oeis.org/A014486/b014486.txt)、[b082358.txt](https://oeis.org/A082358/b082358.txt) | 0–23713 |
| 迭代映射 | [b122237.txt](https://oeis.org/A122237/b122237.txt) | 0–57 |
| 两条路径的整数值 | [b122242.txt](https://oeis.org/A122242/b122242.txt)、[b122245.txt](https://oeis.org/A122245/b122245.txt) | 1–1650 及 1–1024 |
| 两条中点高度 | [b402822.txt](https://oeis.org/A402822/b402822.txt)、[b402823.txt](https://oeis.org/A402823/b402823.txt) | 各 1–10000 |

表格以后可能增长。脚本按本次复核的范围检查文件行数，以便发现版本差异。压缩包内不再分发 OEIS 的数表。
