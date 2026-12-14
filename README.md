# 多项式三项等和的 Lean 证明

取有限集合 $A$ 和整系数多项式 $P$，研究等式

$$
P(x_1)+P(x_2)+P(x_3)=P(y_1)+P(y_2)+P(y_3),\qquad x_i,y_j\in A.
$$

本项目包含平移参数的精确上界、短区间上的排除定理、达到临界尺度的构造，以及控制全部有序解数的条件定理。**尚未证明任意集合上的六阶矩目标，也未证明哥德巴赫猜想。** 此处没有提出学术优先权主张。

## 六数互异、普通和不同的三立方等和

在 $[b,b+H]$ 中选择六个互不相同的正整数，分成两组三元组，要求立方和相等而普通和不同。设 $b,H$ 为正整数，记 $Z=18b-2H^2+7H$。

| 结果 | 范围 | 核验 |
| --- | --- | --- |
| $Z<\sqrt{H/2}-26$ | 所有 $H\ge256$ 的解 | [Lean 上界](PolynomialSums/Limit.lean) |
| $Z>\sqrt{H/2}-33$ | 一个宽度无界的多项式族 | [Lean 构造](PolynomialSums/Limit.lean) |
| $Z\ge-36$ 时每对 $b,H$ 至多一组解，忽略排列和交换 | $H\ge256$ | [Lean 唯一性](PolynomialSums/SecondOrder.lean) |

前两条确定了 $Z/\sqrt H$ 沿可行解的上极限为 $1/\sqrt2$。再用整数参数消元，可以把 $Z-\sqrt{H/2}$ 的上极限确定为 $-523/16$，这一步为**纸笔证明**。详见[上界与构造](SecondOrder.md)、[常数项推导](ConstantTerm.md)和[端点集中及计数](Transition.md)。

例如 $H=1660$、$b=305532$。将 $(537,562,568)$ 和 $(0,1,1660)$ 同时加上 $b$，得到两组三元组，立方和相等，普通和恰好相差 6。在仓库根目录运行 `python boundary.py 307 547 1660` 可枚举这些宽度在 $Z\ge-36$ 范围内的解。运行 `python check_defect.py` 可复核整数验算。

## 允许普通和相等时的精确区间边界

在整数区间 $[b,b+H]$ 中寻找两组三元组，要求立方和相等，且两组不共享数值。组内允许重复。记满足这些条件的最大整数起点为 $F(H)$。

对**所有整数宽度 $H\ge136$**，分解至多八个整数就可以精确求出 $F(H)$。令 $H=4m+j$，其中 $0\le j\le3$。下表列出 $2F(H)$ 的上界和达到上界的全部情形，其中 $n$ 是非负整数。

| $j$ | $2F(H)$ 的上界 | 取等条件 |
| --- | --- | --- |
| 0 | $4m^3-6m$ | 总成立 |
| 1 | $4m^3+m^2-2m-1$ | $m=n^2+n+1$ |
| 2 | $4m^3+2m^2-2m-2$ | $m=2n^2$ |
| 3 | $4m^3+7m^2+m-2$ | $m=n^2$ |

例如 $F(137)=F(138)=78\,535$，而 $F(139)=82\,601$。见[证明、算法和任意短区间子集上的计数界](Frontier.md)。运行 `python frontier.py 137 138 139` 可查看达到最大值的三元组，`python check_frontier.py` 可复核枚举测试。

### 宽度为 4 的倍数时

对每个整数 $m\ge33$，在 $[b,b+4m]$ 内能找到两组不共享数值的三元组，使两组立方和相等的**最大整数起点**恰好是

$$
b_{\max}=2m^3-3m.
$$

达到上界时允许同一组内有重复数。另有六个数全不相同的构造，在任意充分大的宽度 $H$ 下，最大起点与 $H^3$ 的比值仍趋于 $1/32$。详见[精确公式、构造和渐近推论](SharpCubic.md)。其中有限定理已在 Lean 中核验，渐近推论给出纸笔证明。

## 临界宽度内的有序解计数

若 $H\ge1$ 且 $H^3<64b$，对区间 $[b,b+H]$ 的任意整数子集，两侧不共享数值的有序三立方等和解数至多为

$$
72\sum_{h=1}^H\left(\tau(\lfloor 2b/h\rfloor+2)+\tau(\lfloor 2b/h\rfloor+3)\right).
$$

这里 $\tau$ 是正约数个数。Lean 定理 `SharpCubic.critical_full` 按两组有序因数对的并集计数。借助初等约数界可推出 $O_\varepsilon(H^{1+\varepsilon})$，见[第五节的纸笔推论](Frontier.md#五临界范围内按跨度计数)。

## 两个可以直接检验的例子

- **平移最多两次，且三次幂时恰能取到两次。** 固定两组三元组 $(8,27,41)$ 和 $(0,31,39)$，给全部六个数同时加 $t$。两组三次幂之和的差恰好是 $6(3t-1)(t-1)$，所以 $t=1/3$ 与 $t=1$ 都给出等和。更一般地，对任意整数 $d\ge 3$ 和任意两组非负实数三元组，只要两组之间不共享数值，能使两组 $d$ 次幂和相等的正实数 $t$ 至多有两个。组内允许重复。
- **三次幂在较短区间里也能出现等和。** 有 $122^3+138^3+142^3=127^3+129^3+146^3=7\,307\,208$。这是另一个无限族的首例。对整数 $k\ge 2$，令 $b=18k^3-11k$，给 $(0,9k-2,9k+2)$ 和 $(3k-1,3k+1,12k)$ 的每个坐标加上 $b$，两组三次幂和相等，且两组不共享数值。

## 证明目录

| 模块 | 主要定理及范围 |
| --- | --- |
| [SharpCubic.lean](PolynomialSums/SharpCubic.lean) | `SharpCubic.largest_start` 给出精确最大起点，`SharpCubic.six_distinct` 给出不同数值的构造。 |
| [Span.lean](PolynomialSums/Span.lean) 和 [Frontier.lean](PolynomialSums/Frontier.lean) | `SharpCubic.normalize` 确定两个端点的位置，`SharpCubic.largest_iff` 把极值问题化为因数枚举。 |
| [Envelope.lean](PolynomialSums/Envelope.lean) | `SharpCubic.envelope` 和 `envelope_iff` 证明三个余数类的上界与取等条件。 |
| [Endpoints.lean](PolynomialSums/Endpoints.lean) 和 [LocalCount.lean](PolynomialSums/LocalCount.lean) | `SharpCubic.endpoint_bound` 和 `local_bound` 通过最大公因数之和控制解数，包括两侧所有排列。 |
| [Defect.lean](PolynomialSums/Defect.lean) 和 [Stability.lean](PolynomialSums/Stability.lean) | `sum_rigid` 证明 $H^2\le9b+2H+18$ 时普通和必相等。`stability` 和 `sorted_unique` 给出集中性和补全唯一性。 |
| [BoundaryCount.lean](PolynomialSums/BoundaryCount.lean) | `transition_bound` 在普通和可以不等的范围内，用端点附近的元素数控制额外贡献。 |
| [SecondOrder.lean](PolynomialSums/SecondOrder.lean)、[PellFamily.lean](PolynomialSums/PellFamily.lean) 和 [Limit.lean](PolynomialSums/Limit.lean) | `forced_triple`、`last_unique`、`pell_collision`、`optimal_upper` 和 `optimal_lower` 处理六数互异且普通和不同的情形。 |
| [Shifts.lean](PolynomialSums/Shifts.lean) | `PowerShiftRigidity.at_most_two` 及 `total` 控制单对三元组和有限平移集合。`TripleShiftBudget.sharp_example` 给出两根例子。 |
| [Intervals.lean](PolynomialSums/Intervals.lean) | `CubicProgressionHeight.height_box`、`interval_family` 和 `sharp_family` 给出三次幂限制与构造。`QuarticShortInterval.height_cases` 给出四次幂短区间限制。`PolynomialProgressionHeight.far_progression` 处理任意固定的次数至少为三的整系数多项式。 |
| [Matching.lean](PolynomialSums/Matching.lean) | `MatchingReduction.hereditary_finite` 从互不共用下标的表示数推出所有子集的等和上界。`MatchingExtraction.extract` 给出同时处理有限多个多项式的子集抽取判据。 |
| [Exceptional.lean](PolynomialSums/Exceptional.lean) | `Exceptional.two_colour` 和 `difference_bound` 只用带符号和值表的一行和一列，控制例外值的贡献。 |
| [Reduction.lean](PolynomialSums/Reduction.lean) | `Exceptional.finite_bound` 将常规值、重复值和例外值合并，对全部有序解给出显式条件上界。详见[推导和适用范围](Counting.md)。 |

例如，若 $1\le H\le b$、$4b>33H^2$ 且 $b^2>15H^5$，四次幂在整数区间 $[b,b+H]$ 内没有两侧不共享数值的三项等和解。[Checks.lean](Checks.lean) 包括 $b=10^{12}, H=36\,000$ 的形式化推论。

## 复核

使用 [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) 和 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。装好 Elan 和 Git 后，在仓库根目录依次执行

```sh
lake env lean --version
lake exe cache get
lake build
lake env lean Checks.lean
```

保留仓库中的 `lean-toolchain` 和 `lake-manifest.json`。`Checks.lean` 会列出 62 个主要定理所依赖的公理，并检查五个具体例子。独立项目仅导入 Mathlib 和本仓库模块。

## 与三立方和问题的关系

在 $P(x)=x^3$、$A=\{1,\ldots,M\}$ 时，全部有序解数就是三次 Weyl 和的六阶矩。完整目标是对每个 $\varepsilon>0$ 得到 $O_\varepsilon(M^{3+\varepsilon})$。本仓库的平移定理固定了两组三元组，允许平移参数改变。六阶矩问题固定参数，要求把所有三元组对的贡献一起控制。这两个量词的次序至关重要。

相关背景可参阅 [Sums of three positive cubes](https://doi.org/10.1112/jlms.70554) 和 [Sums of cubes and the Ratios Conjectures](https://arxiv.org/abs/2108.03398)。这些文献提供六阶矩的研究背景，项目中的 Lean 证明不以文献里的未证假设为前提。
