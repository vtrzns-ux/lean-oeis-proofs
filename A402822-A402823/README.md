# 两条 Dyck 路径的中点高度最终以 4 为周期

[OEIS A402822](https://oeis.org/A402822) 和 [OEIS A402823](https://oeis.org/A402823) 是 Antti Karttunen 在 2026 年 12 月给出的两条序列。两题都观察到奇数项似乎总等于 1，并询问序列是否最终周期。这里用 Lean 4.36.0 证明两点，同时确定最早起点和所有可能的周期。工程仅依赖 Lean 自带的标准库。

| 序列 | 从此项开始重复 | 重复的四项 | 此前最后一次不符合 $a(n)=a(n+4)$ |
| --- | ---: | --- | --- |
| A402822 | 665 | 1，4，1，2 | $a(664)=4,\ a(668)=2$ |
| A402823 | 651 | 1，4，1，2 | $a(650)=4,\ a(654)=2$ |

对两条序列和每个正整数 $n$，都有 $a(n)=1\iff n$ 为奇数，偶数项只能取 2 或 4。设 $N_0$ 为表中起点。对任意下标 $N$ 和正整数 $p$，有

$$
\bigl(\forall n\ge N,\ a(n+p)=a(n)\bigr)
\quad\Longleftrightarrow\quad N\ge N_0\ \land\ 4\mid p .
$$

因此，改用更大的周期也无法把起点向前移。两条序列还满足 $A402822(n+14)=A402823(n)$，其中 $n\ge651$。

## 如何复核

**只运行一次时**，可以单独取出 [DyckMidpoints.lean](DyckMidpoints.lean)，在装有 Lean 4.36.0 的环境中运行以下命令。该文件只导入 `Std`。它由 `standalone.py` 按依赖顺序合并，包含两个原题的定理和审计命令。`python standalone.py --check` 可核对它是否与全部模块一致。见 [SINGLE.txt](SINGLE.txt)。

```sh
lean DyckMidpoints.lean
```

**按模块复核时**，使用支持 `lean-toolchain` 的 elan，或直接把 Lean 4.36.0 的可执行文件放入 PATH。在本目录运行

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

也可以用 Python 3.9 或更高版本在临时空目录重编译全部模块并核对公理清单。

```sh
python verify.py
```

若 PATH 中还装有兼容的 `leanexport`、`leanchecker`、`lean4lean` 和 `con-leche`，可以运行 `python verify.py --independent` 导出证明并分别重放。通常的 Lake 构建无需这些附加工具。实际运行记录见 [VERIFICATION.txt](VERIFICATION.txt) 和 [LAKE.txt](LAKE.txt)。有限计算采用 `decide +kernel`，没有使用 `native_decide`、`sorry`、`admit` 或自设公理。

## 从原题读到定理

直接看 [OEIS.lean](OEIS.lean) 的 `Midpoint.answer_822` 与 `Midpoint.answer_823`。这两个定理用到了原始编号链

$$
A402820(A014486(A122241(n))),\qquad
A402820(A014486(A122244(n))).
$$

[主证明](A402822.lean) 的 `A402822_periods`、`A402823_periods` 是相同结论的树形式。`A402822_tail`、`A402823_tail` 给出按模 4 分类的公式。`last_exceptions` 把最后四个关键值写成了可检查的等式。

[Midpoint/Decode.lean](Midpoint/Decode.lean)、[Rank.lean](Midpoint/Rank.lean)、[Dyck.lean](Midpoint/Dyck.lean) 和 [Maps.lean](Midpoint/Maps.lean) 证明了编号和树之间的对应。A014486 按数值严格递增，恰好列出每个前缀高度非负、最后高度为零的所有二进制串，空串编码为 0。A082358 是置换。A057548 依次列出内部不返回零的非空路径的编号。A122237 先用 A082358，再用 A057548。分别从编号 4 和 5 开始，即从二进制 101010 和 101100 开始。直接枚举编号只用来确定语义，证明大下标时用树递推。

## 证明思路

**1. 路径与整数。** 用 $E$ 表示空树，$N(l,r)$ 表示节点，$|t|$ 是内部节点数。空树对应空串，节点编码为 $1\,w(l)\,0\,w(r)$。全串恰有 $|t|$ 个 1 和同样多的 0。前半段的「1 减 0」等于后半段的「0 减 1」。后者正是 A402820 对这个整数的算法。[Binary.lean](Midpoint/Binary.lean) 的 `height_code` 验证了整数位数、除以 2 取位及两种高度的一致性。

**2. 为什么奇数项必定为 1。** 记 $F$ 为 A082358 对树的作用，$W(t)=N(t,E)$。一步演化为 $W(F(t))$，每步大小增加 1。[Tree.lean](Midpoint/Tree.lean) 对应 OEIS 所给的根变换 A123496 和递归方案 FORK。设 $G=F\circ W$。从第二项起关注形状 $W(N(l,r))$。当 $l$ 非空时，下一项是 $W(N(G(r),F(l)))$。因此左右两块的大小从 $(u,v)$ 变为 $(v+1,u)$。

第 $2m+2$ 项的两块大小是 $(m+2,m)$，第 $2m+3$ 项是 $(m+1,m+2)$。后一种情形的前半串恰好是 $11\,w(l)\,0$，高度等于 1。第一项直接核对。前一种情形的前半串是 11 加上去掉末两位的 $w(l)$。这两位仅可能为 10 或 00，对应高度 2 或 4。见 [Balance.lean](Midpoint/Balance.lean)。

**3. 为什么最终周期不会再被打破。** 偶数行的左块每两行更新一次，更新函数是 $H=G\circ F$。记 $J=N(E,E)$，再定义

$$
L(t)=N(E,N(J,t)),\qquad R(t)=N(J,N(t,E)),\qquad B(t)=N(N(t,J),J).
$$

按根的形状展开，得到 $H(L(t))=R(H(t))$，$H(R(t))=L(F(G(t)))$。当 $u$ 非空时，

$$
H^2(L(B(u)))=L\bigl(B(W(F(F(H(u)))))\bigr).
$$

右边 $B$ 内的树仍然非空。所以，只要左块有一次是 $L(B(u))$，每过四行都会重新具有这种外形。这类左块以 10 结尾，下一次偶数行的左块则以 00 结尾。由此得到永久的交替。这个外形不变量借鉴了已有中心位问题的证明，相关作者及链接见 [SEARCH.md](SEARCH.md)。这里的统一递推和两个高度结论可在 [Return.lean](Midpoint/Return.lean) 复核。

**4. 从哪一行起生效。** [Entry.lean](Midpoint/Entry.lean) 中两次有限的内核计算分别从第 664 和 650 行对应的左块出发，核对连续四个偶数行的末两位，并验证第 672 和 658 行已进入上述外形。中间缺口由这四个值和奇数项定理填满。对之后无穷多行使用归纳证明。两题周期内仅有一个位置取 2，所以任意最终周期都必须把这个位置送回相同的模 4 剩余类。最后一次例外随即排除更早的起点。

## 复核范围和来源

查重覆盖 OEIS 条目与历史、GitHub 相关代码及提交、arXiv 和书目数据库。已找到同一组树上某个中心位的早期证明。这里完整处理了中点高度及最早起点，不主张全球首证或同行评审。外部资料的出处、与本项目的关系及可重复的数表核对见 [SEARCH.md](SEARCH.md) 和 [TABLES.txt](TABLES.txt)。所有 Lean 定理均不依赖网络、Python 结果或 OEIS 数表。
