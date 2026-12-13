# 144 为什么恰好是最大公约数

**结论**　对 [OEIS A403338](https://oeis.org/A403338) 的所有正整数下标，$144\mid a(n)$，并且 $\gcd(a(1),a(2),\ldots)=144$。常数项 $a(0)=1$ 必须排除。

Karan Sharma 在 [OEIS A403338 第 9 版](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A403/A403338.seq#L5-L7) 把这条整除性标为经验观察，记录了到 $n=10000$ 的验证。这里将其作为猜想，直接用整数形式幂级数证明。查重范围见 [检索记录](SEARCH.md)。

例如，$a(1)=-244140624=144\cdot(-1695421)$，$a(2)=-14085427824=144\cdot(-97815471)$。下面的证明对任意正整数下标都成立。

## 一份简短证明

令 $r_k=k(3k+1)/2$。原数列由下式定义。

$$
D(q)=\prod_{j\ge1}(1-q^j),\qquad
T(q)=\sum_{k\in\mathbb Z}(-1)^k(6k+1)^{12}q^{r_k}.
$$

$$
A(q)=\sum_{n\ge0}a(n)q^n=\frac{T(q)}{D(q)}.
$$

[欧拉五边形数定理](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Combinatorics/Enumerative/Pentagonal/PowerSeries.lean) 给出 $D(q)=\sum_{k\in\mathbb Z}(-1)^k q^{r_k}$。因此 $T(q)$ 和 $D(q)$ 的指数一一对应，可以逐项相减。

注意 $(6k+1)^2=1+24r_k$。按二项式定理展开，六次方中的一次项带有因子 $6\cdot24=144$，其余非常数项带有因子 $24^2=576$。所以

$$
(6k+1)^{12}-1=(1+24r_k)^6-1\equiv0\pmod{144}.
$$

因此 $T-D$ 的每个系数都能被 $144$ 整除。因为 $D(0)=1$，它的倒数仍是整数系数幂级数。由 $A-1=(T-D)D^{-1}$，所有 $n\ge1$ 均满足 $144\mid a(n)$。

**为什么不能再大？** 若 $d$ 整除所有正次项，便也整除 $D(A-1)=T-D$ 的每个系数。不同整数 $k$ 给出不同的 $r_k$，因为 $r_k=r_j$ 意味着 $(k-j)(3(k+j)+1)=0$。取 $k=-1,1,2$，即看 $q^1,q^2,q^7$ 三项，得到

$$
d\mid\gcd(5^{12}-1,7^{12}-1,13^{12}-1)=144.
$$

这就证明了最优性。整个推理只用到原生成函数，无须假设条目中列举的其他等价公式。

## 推广到任意正偶次幂

把分子中的指数 $12$ 换成 $2m$，记新系数为 $a_m(n)$。对所有整数 $m\ge1$，

$$
\gcd_{n\ge1} a_m(n)=2^{3+v_2(m)}3^{1+v_3(m)}.
$$

$v_p(m)$ 表示 $m$ 的质因数分解中 $p$ 的指数。取 $m=6$ 得到 $2^4\cdot3^2=144$。

同一论证把公因子问题化成求所有 $(1+24r_k)^m-1$ 的公因子。[指数提升引理](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/Multiplicity.lean) 给出 $2$ 和 $3$ 的指数下界。取 $k=-1$ 时 $r_k=1$，两个下界同时达到。对任意素数 $p>3$，可以使 $6k+1=p$ 或 $-p$，这时 $(6k+1)^{2m}-1\equiv-1\pmod p$，排除了其他质因子。

## 复核与源码

[主证明](A403338.lean) 可以在 Lean 与 Mathlib 均为 4.36.0 的环境内单独编译。它只导入 Mathlib。打开文件可搜索以下定理名。

| 定理名（命名空间 A403338） | 验证内容 |
|---|---|
| `divisible`、`a_zero` | 对全部正整数的整除性及边界值 |
| `sharp`、`greatest` | 精确刻画所有公因子并证明最大值 |
| `original_sharp` | 将无穷和、无穷积直接写入结论，方便核对原题 |
| [`family_sharp`](A403338/General.lean) | 任意正偶次幂的公因子公式 |
| [`initial_values`](A403338/Examples.lean) | 用有限卷积核对第 0 至 16 项，主证明不依赖这一核对 |

安装 elan 和 Git 后，进入本仓库的 `A403338` 目录，运行以下命令。第一次获取 Lean 和 Mathlib 需要联网。

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

准备好 Lake 环境后，可用 `python verify.py` 在空的临时目录中重新编译，警告按错误处理。若能调用 `leanexport`、`leanchecker`、`lean4lean` 和 `con-leche`，还可运行 `python verify.py --independent` 导出并复核证明项。脚本支持 Python 3.9 或更高版本，无需安装第三方 Python 库。

[审计文件](Audit.lean) 列出 18 条结论的公理依赖。[本机复核日志](VERIFICATION.txt) 包含源码散列和各检查器的输出。通用证明没有使用 `sorry`、自设公理或 `native_decide`。有限整数运算由内核验证。

题面和初值来自 [OEIS Foundation](https://github.com/oeis/oeisdata#license) 的 A403338 条目，依 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) 标注来源。本文将原观察改写为中文，并另行给出证明和推广。
