# 三立方等和中普通和的变化与端点计数

设 $b,H$ 为正整数，$A$ 为 $\{0,\ldots,H\}$ 的任意子集。考察 $x,y\in A^3$ 满足

$$
\sum_{i=1}^3(b+x_i)^3=\sum_{i=1}^3(b+y_i)^3.
$$

记 $S(x)=\sum_i x_i$。交换两侧使得 $D=S(x)-S(y)\ge0$。下文的计数保留原来的两侧顺序与组内排列，并要求两侧不共享数值，允许同侧重复。单个解的不等式无须跨侧不相交。

## 1. 普通和必然相等的范围

若 $D>0$，则

$$
6\mid D,\qquad 9Db+2DH+3D^2<6H^2.
$$

因此只要 $H^2\le9b+2H+18$，就有 $D=0$。见 [Defect.lean](PolynomialSums/Defect.lean) 的 `defect_dvd`、`defect_bound` 和 `sum_rigid`。

第一条来自 $t^3\equiv t\pmod6$。对第二条，令

$$
G(y)=9\sum_i(b+y_i)^3-(3b+S(y)+D)^3.
$$

由左侧三数的立方均值不等式，$G(y)\ge0$。固定其中两个坐标 $u,v$ 时，关于剩下坐标 $t$ 的导数符号与 $2t-u-v-D$ 相同。因此把它移至某个端点可使 $G$ 不减。Lean 中直接展开三次式作差，证明同一结论。依次处理三个坐标，只需考察立方体的顶点。

令 $Q=9Db+2DH+3D^2-6H^2$。在两个非平凡顶点直接得到

$$
\begin{aligned}
-12G(H,0,0)&=(36b+16H)Q+D((2H-3D)^2+3D^2),\\
-12G(H,H,0)&=(36b+40H)Q+D((8H-3D)^2+3D^2)+120H^3.
\end{aligned}
$$

若 $Q\ge0$，这两处 $G$ 均为负。在三个坐标全相等的顶点也有 $G<0$，矛盾。

### 首项常数的最优性

对每个整数 $n\ge2$，取

$$
\begin{aligned}
H&=6n^2+13,\qquad b=4n^4+15n^2+12,\\
x&=(2n^2+6,2n^2+7-n,2n^2+7+n),\\
y&=(0,1,H).
\end{aligned}
$$

这六个数互异，$D=6$，两侧立方和相等，且 $18b=2H^2-7H-31$。所以 $b/H^2$ 从下方趋近 $1/9$。`quadratic_family` 核验了恒等式，`quadratic_sharp` 对每个小于 $1/9$ 的有理系数给出了任意大宽度下的反例。关于线性修正与更精确的误差阶，见[六个数互异的情形](SecondOrder.md)。

## 2. 普通和不同的解集中在哪里

设

$$
V(x)=\sum_{i<j}(x_i-x_j)^2,\qquad
d_H(t)=\min(t,H-t),\qquad E=2H^2-18b-36.
$$

若 $D>0$ 且 $H^2\le 2bD$，则 [Stability.lean](PolynomialSums/Stability.lean) 中的 `spread_defect` 给出

$$
V(x)+H\sum_i d_H(y_i)+3bD+D^2\le 2H^2.
$$

证明只需立方展开和 $V(x)=3\sum_i x_i^2-S(x)^2$。记 $C(x)=\sum_i x_i^3$。原式等价于

$$
b(V(x)-V(y)+3bD+D^2)=C(y)-2bD S(y)-C(x).
$$

右侧不超过零，因为 $C(y)\le H^2S(y)$。另一方面，

$$
H\left(2H^2-V(y)-2\sum_i y_i(H-y_i)\right)
=2\prod_i y_i+2\prod_i(H-y_i)\ge0.
$$

结合 $2t(H-t)\ge H d_H(t)$ 即得结论。

特别地，**当 $H^2\le12b$ 时，普通和不同就强制 $D=6$，且**

$$
V(x)+H\sum_i d_H(y_i)\le E.
$$

这里排除 $D\ge12$ 用第一节的严格不等式。该式同时限制了两组数，普通和较大的一组内部间距小，较小的一组贴近区间端点。对应定理为 `stability`。

## 3. 何时至多只有一种补全

固定普通和与立方和。如果两组已经排序的三元组 $x,u$ 都有 $V\le E$，且 $E^3<1458b^2$，则它们完全相同。见 `sorted_unique`。

若两组最小项相同，余下两数和相等，由立方和也相等可知乘积相同。如果最小项不等，设 $x_1<u_1$。用 [Span.lean](PolynomialSums/Span.lean) 的 `ordered_of_sum` 和 `Pattern.height`，对实际跨度 $h=u_3-x_1$ 得 $32b\le h^3$。另一方面，

$$
(S(x)-3x_1)^2\le2V(x),\qquad (3u_3-S(u))^2\le2V(u).
$$

因此 $9h^2\le8E$，与 $E^3<1458b^2$ 矛盾。这个唯一性结论对任意正起点成立。

## 4. 任意子集的计数上界

设 $H^2\le12b$ 且 $E^3<1458b^2$。记

$$
A_{\rm edge}=\{t\in A:H d_H(t)\le E\}.
$$

两侧普通和不同的有序解数满足

$$
R_{\ne}\le12|A_{\rm edge}|^3.
$$

事实上，普通和较小的一组三个数都在 $A_{\rm edge}$ 内。一旦选定该有序三元组，另一侧的普通和与立方和便全部确定。第二节给出 $V\le E$，第三节保证排序后的补全至多一种。两侧方向与另一侧排列合计至多 $2\cdot3!=12$ 种。若 $E<0$，端点集合为空。

普通和相等的解在任意正整数区间上都满足[端点最大公因数估计](Frontier.md#四任意短区间子集的有序解数)。将两部分相加，全部有序解数满足

$$
R\le72\sum_{\substack{a,c\in A\\a<c}}\sum_{j=1}^{\left\lfloor(c-a)^3/(32(b+a))\right\rfloor}
\gcd(c-a,j)+12|A_{\rm edge}|^3.
$$

见 [LocalCount.lean](PolynomialSums/LocalCount.lean) 的 `balanced_bound`、`window_bound` 和 [BoundaryCount.lean](PolynomialSums/BoundaryCount.lean) 的 `unbalanced_bound`、`transition_bound`。当第一节的条件成立时可直接删去最后一项。此外，原有的 `critical_bound` 在 `critical_full` 中只需 $H^3<64b$ 和 $H\ge1$。

**纸笔推论。** 若 $0\le E\le K H$，固定 $K$，则充分大的 $H$ 自动满足本节假设。此时 $|A_{\rm edge}|\le 2(\lfloor K\rfloor+1)$，故 $R_{\ne}\le96(\lfloor K\rfloor+1)^3$，上界与区间宽度无关。这里控制的是普通和不同的部分。对任意长区间，还需要估计普通和差可以取很多值时的总贡献。
