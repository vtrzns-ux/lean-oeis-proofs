# 当斜边数达到上限时，有多少种完美匹配？

**OEIS A403080 的完整证明**　[单文件 Lean 证明](A403080Standalone.lean) · [分模块主定理](A403080.lean) · [查重记录](SEARCH.md) · [复核日志](VERIFICATION.txt)

Dawid Ryłko 在 [OEIS A403080 第 9 版](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403080.seq#L5-L13) 提出了下面的计数猜想，原条目记载它在 $n\le 10$ 的范围内成立。[作者的说明](https://github.com/dawidrylko/lattice-dimers/blob/21ac5f6d2b5c7f3ee62442454d7cbf370bd44286/oeis/A403080/README.md#L27-L41) 已给出斜边数量的上界，也提示可以尝试将计数分成独立因子。下面给出具体的分类、反向构造和计数。

**相关工作**　GitHub 上另有 [aarushvan/math-conjectures 的文字证明](https://github.com/aarushvan/math-conjectures/blob/65a9d801757b17e89230ab6490058fb706163e71/13-oeis-a403080-diagonal-grid/PROOF.md)，也采用斜线分组与双射计数。这里给出可由 Lean 4 复查的实现，包含空棋盘和无向边集两种表述的核对，不主张首证。

## 题目与结论

在 $2n\times 2n$ 个格点上，每个点要和另一个点配成一对，每个点恰好用一次。可以横向或纵向走一步，也可以沿左上至右下的方向走一步，即连接 $(i,j)$ 和 $(i+1,j+1)$。所有边都无向。棋盘位置固定，旋转或反射后得到的不同边集分别计数。

令 $T(n,k)$ 为使用恰好 $2k$ 条斜边的完美匹配数。**斜边数的最大值为 $2n(n-1)$，达到它的匹配数为**

$$
T(n,n(n-1))=
\begin{cases}
(n!)^2, & n\text{ 为偶数},\\
(n-1)!(n+1)!, & n\text{ 为奇数}.
\end{cases}
$$

空棋盘只有空匹配，符合 $n=0$ 的公式。以下先设 $n\ge 1$。

## 证明

### 1. 斜边最多时，哪些点要留给横竖边？

行列从 $0$ 开始编号。沿着允许的斜边方向把棋盘拆成平行线。给点 $(i,j)$ 定义斜线编号 $d=i+2n-1-j$，在线上的位置为 $t=\min(i,j)$。各线长度依次为

$$
1,2,3,\ldots,2n-1,2n,2n-1,\ldots,3,2,1.
$$

斜边连接同一条线的相邻位置。横竖边连接编号相差 $1$ 的两条线，恰好有一端在奇数长度的线上。把用横竖边配走的点称为**留点**。

共有 $2n$ 条奇数长度的线，每条至少有一个留点。因此横竖边至少有 $2n$ 条。全部边共 $2n^2$ 条，所以斜边至多有 $2n(n-1)$ 条。等号成立当且仅当每条奇数长度的线恰有一个留点。

### 2. 为什么必须相邻两两分组？

此后只看取到上界的情况。每条偶数长度的线最多接受两条横竖边，因为它两侧的奇数长度线各自只有一个留点。它的留点数必须为偶数，所以只能是 $0$ 或 $2$。接受两条时，两侧各来一条。

最外侧的第 $0$ 号线只能连向第 $1$ 号线。于是第 $1$ 号线还必须连接第 $2$ 号线。现在第 $2$ 号线已用完它唯一的留点，第 $3$ 号线不能再从它接收留点，所以第 $3$ 号线的全部点都沿线配对。重复这一推理，得到 $n$ 组互不干扰的三条线

$$
(4r,4r+1,4r+2),\qquad 0\le r<n.
$$

位于相邻组之间的第 $4r+3$ 号线没有留点。留点确定后，同一条线上剩余的每段连续格点必须有偶数个，且只有一种相邻配法，即从段首依次配对。

### 3. 一组恰有 $j(j+1)$ 种配法

设中间线长 $2j$，位置从 $0$ 到 $2j-1$。它的两个留点按从小到大的顺序记为 $u,v$。两端和中间三段都必须有偶数个点，因此

$$
u=2s,\qquad v=2t+1,\qquad 0\le s\le t<j.
$$

两个留点中有一个接向上一条线，另一个接向下一条线。**两种分派都可实现，且每种恰好实现一次。** 下面核对这个关键步骤。

相邻两条斜线长度相差 $1$。短线上位置 $b$ 的点，恰好能通过横竖边连接长线上的位置 $b$ 和 $b+1$。每条奇数长度的线只留一个点，其位置必须是偶数，才能使左右两段都有偶数个点。因此中间线上的位置 $x$ 一旦选定，邻线上的留点就被唯一确定。

- 邻线较短时，取 $2\lfloor x/2\rfloor$。
- 邻线较长时，取 $2\lceil x/2\rceil$。

这两个规则在线端点也都给出有效位置。其余点在各自的偶数长度区间内依次配对，得到唯一的完美匹配。反过来，每个匹配都能恢复留点及其分派。于是该组共有

$$
2\sum_{t=0}^{j-1}(t+1)=j(j+1)
$$

种配法。Lean 用一个等价的双射来计数。把接向第 $4r$ 和 $4r+2$ 号线的中间线位置分别记为 $x,y$。取 $0\le a\le j$、$0\le b<j$，令

$$
(x,y)=
\begin{cases}
(2a,2b+1), & a\le b,\\
(2a-1,2b), & a>b.
\end{cases}
$$

逆映射为 $(a,b)=(\lceil x/2\rceil,\lfloor y/2\rfloor)$。

### 4. 乘积化为阶乘

第 $r$ 组的中间线长度为 $2j_r$，其中 $j_r=\min(2r+1,2n-2r-1)$。令 $m=\lfloor n/2\rfloor$、$h=n-m$。从第一组起数 $m$ 组，半长依次为 $1,3,\ldots,2m-1$。剩下 $h$ 组倒过来读，半长依次为 $1,3,\ldots,2h-1$。每组都有可行配法，所以斜边上界确实可达。各组独立，故总数为

$$
\prod_{r=0}^{n-1}j_r(j_r+1)=(2m)!\,(2h)!.
$$

代入 $n$ 的两种奇偶性即得原猜想。例如 $n=3$ 时，三组中间线长度为 $2,6,2$，得到 $2\times 12\times 2=48$ 种匹配，每种使用 $12$ 条斜边。

## 如何核对 Lean 证明

Lean 与 Mathlib 固定为 4.36.0。最简便的办法是在已有相应 Mathlib 的项目中运行单文件版。它只导入 Mathlib，包含全部构造和两种计数方式。

~~~sh
lake env lean -DwarningAsError=true A403080Standalone.lean
~~~

安装 elan 和 Git 后，进入本仓库的 `A403080` 目录，运行下列命令。第一次准备依赖需要联网。

~~~sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

准备好 Lake 环境并安装下文列出的检查器后，可以运行以下命令，从空目录重新编译并重放证明项。脚本使用 Python 3.9 或更高版本的标准库。

~~~sh
python verify.py --independent
~~~

不加 `--independent` 时只检查逐文件编译和 31 个公理报告。加上它会用 `leanexport` 导出证明及其依赖，交给 `leanchecker`、`lean4lean` 和 `con-leche --verified`。脚本和 [审计文件](Audit.lean) 使用模块版。单文件与模块版包含相同的定理，不要在同一文件中同时导入两者。

| 要核对的内容 | 源码和定理 |
|---|---|
| 原题中所有顶点、邻接关系和斜边计数 | [A403080.lean](A403080.lean) 的 `original_statement`，定理陈述直接展开全部定义 |
| 斜边上界可达，偶数与奇数两种结果 | [A403080.lean](A403080.lean) 的 `maximum`、`conjecture`、`even_case` 和 `odd_case` |
| 棋盘与斜线坐标互换、配对计数保持 | [Geometry.lean](A403080/Geometry.lean) 和 [Grid.lean](A403080/Grid.lean) |
| 区间配对、上界等号条件与强制分组 | [Lines.lean](A403080/Lines.lean)、[Counting.lean](A403080/Counting.lean) 和 [Blocks.lean](A403080/Blocks.lean) |
| 从每组的选择构造合法棋盘 | [Fill.lean](A403080/Fill.lean) 和 [Construction.lean](A403080/Construction.lean) |
| 无重无漏的双射、阶乘乘积 | [Bijection.lean](A403080/Bijection.lean) 和 [Product.lean](A403080/Product.lean) |
| 用无向边集合来定义匹配 | [Edges.lean](A403080/Edges.lean) 的 `matching_count` 对所有 $n,k$ 建立等价计数，`conjecture_edges` 给出阶乘公式 |
| 作者公开的前 11 行末项 | [Examples.lean](A403080/Examples.lean) 的 `check_rows`，主证明不依赖数据 |

[完整复核记录](VERIFICATION.txt) 含编译器版本、文件哈希、展开的命题、所用公理和检查器输出。另可执行 `python crosscheck.py`，用独立的逐点动态规划求解 $n=0,\ldots,6$。该程序从棋盘规则出发直接计算最大斜边数和达成最大值的配对数，仅用于小规模复核。

题目与初值来自 Dawid Ryłko、[OEIS Foundation](https://github.com/oeis/oeisdata#license) 的 [A403080](https://oeis.org/A403080)。这里对题面作中文改写并给出证明，题面与数表依 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) 标注来源。
