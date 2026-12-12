# 多项式三项等和的 Lean 证明

取有限集合 $A$ 和整系数多项式 $P$，研究等式

$$
P(x_1)+P(x_2)+P(x_3)=P(y_1)+P(y_2)+P(y_3),\qquad x_i,y_j\in A.
$$

本项目包含平移参数的精确上界、短区间上的排除定理、达到临界尺度的构造，以及控制全部有序解数的条件定理。**尚未证明任意集合上的六阶矩目标，也未证明哥德巴赫猜想。** 此处没有提出学术优先权主张。

## 三立方等和的精确区间边界

对每个整数 $m\ge33$，在 $[b,b+4m]$ 内能找到两组不共享数值的三元组，使两组立方和相等的**最大整数起点**恰好是

$$
b_{\max}=2m^3-3m.
$$

达到上界时允许同一组内有重复数。另有六个数全不相同的构造，在任意充分大的宽度 $H$ 下，最大起点与 $H^3$ 的比值仍趋于 $1/32$。详见[精确公式、构造和渐近推论](SharpCubic.md)。其中有限定理已在 Lean 中核验，渐近推论给出纸笔证明。

## 两个可以直接检验的例子

- **平移最多两次，且三次幂时恰能取到两次。** 固定两组三元组 $(8,27,41)$ 和 $(0,31,39)$，给全部六个数同时加 $t$。两组三次幂之和的差恰好是 $6(3t-1)(t-1)$，所以 $t=1/3$ 与 $t=1$ 都给出等和。更一般地，对任意整数 $d\ge 3$ 和任意两组非负实数三元组，只要两组之间不共享数值，能使两组 $d$ 次幂和相等的正实数 $t$ 至多有两个。组内允许重复。
- **三次幂在较短区间里也能出现等和。** 有 $122^3+138^3+142^3=127^3+129^3+146^3=7\,307\,208$。这是另一个无限族的首例。对整数 $k\ge 2$，令 $b=18k^3-11k$，给 $(0,9k-2,9k+2)$ 和 $(3k-1,3k+1,12k)$ 的每个坐标加上 $b$，两组三次幂和相等，且两组不共享数值。

## 证明目录

| 模块 | 主要定理及范围 |
| --- | --- |
| [SharpCubic.lean](PolynomialSums/SharpCubic.lean) | `SharpCubic.largest_start` 给出精确最大起点，`SharpCubic.six_distinct` 给出不同数值的构造。 |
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

保留仓库中的 `lean-toolchain` 和 `lake-manifest.json`。`Checks.lean` 会列出 23 个主要定理所依赖的公理，并检查两个具体例子。独立项目仅导入 Mathlib 和本仓库模块。

## 与三立方和问题的关系

在 $P(x)=x^3$、$A=\{1,\ldots,M\}$ 时，全部有序解数就是三次 Weyl 和的六阶矩。完整目标是对每个 $\varepsilon>0$ 得到 $O_\varepsilon(M^{3+\varepsilon})$。本仓库的平移定理固定了两组三元组，允许平移参数改变。六阶矩问题固定参数，要求把所有三元组对的贡献一起控制。这两个量词的次序至关重要。

相关背景可参阅 [Sums of three positive cubes](https://doi.org/10.1112/jlms.70554) 和 [Sums of cubes and the Ratios Conjectures](https://arxiv.org/abs/2108.03398)。这些文献提供六阶矩的研究背景，项目中的 Lean 证明不以文献里的未证假设为前提。
