# 高频格点估计 H 与有理斜率估计 E 的补证

设 $t>0$，$D(t)$ 数满足 $m,n\in\mathbb Z_{>0}$、$m^2+n^2\le t^2$ 的有序对，$d(t)=\pi t^2/4-D(t)$。本节证明

$$
\frac{169}{200}t-37\le d(t)\le\frac{231}{200}t+95 .
$$

这里保留圆周上的格点。下面的手工证明仅依赖第 5 节列出的整数检验和通常的一元微积分。第 7 节另行说明 Lean 核验了哪些步骤。

## 1. 八分之一圆盘及端部误差

置 $f(s)=\sqrt{t^2-s^2}$、$z=t/\sqrt2$、$k=\lfloor z\rfloor$。在四分之一盘中，若两坐标都大于 $z$，该点在圆外。两坐标都不超过 $z$ 的正整数点共 $k^2$ 个且全部在圆内或圆上。容斥给出

$$
D(t)=2\sum_{j=1}^k\lfloor f(j)\rfloor-k^2,\qquad
\pi t^2/4=2\int_0^z f(s)\,ds-z^2 .
$$

后一式由同样的两个条形区域和重合正方形的面积得到。

令 $T=t/2+\sum_{j=1}^k f(j)-f(k)/2$，当 $k=0$ 时 $T=0$。在 $[0,z]$ 上，$f'=-s/f(s)\in[-1,0]$，且 $f''=-t^2/f(s)^3<0$。对每个完整单位段 $[j,j+1]$，凹性保证积分不低于梯形面积，左端切线控制积分，故其差至多

$$
(f'(j)-[f(j+1)-f(j)])/2
\le (f'(j)-f'(j+1))/2.
$$

求和后 $0\le R=2(\int_0^k f-T)\le1$。因 $f(z)=z$，在 $[k,z]$ 上 $0\le f(s)-s\le2(z-s)$。故

$$
0\le J=2\int_k^z(f(s)-s)\,ds\le2(z-k)^2\le2,\qquad
0\le f(k)-k\le2 .
$$

令 $\psi(v)=2\{v\}-1$，$S=\sum_{j=1}^k\psi(f(j))$。代入上式逐项相消得到

$$
d(t)-t-S=R+J+k-f(k),\qquad -2\le d(t)-t-S\le3.
$$

这同时处理了 $k=0$ 与末端恰好是整数的情形。以下使用较宽的绝对误差 3。

## 2. 平均窗口如何覆盖整数和

当 $k\ge18$，在 $c\in[9,k-9]$ 上取

$$
j_i=\lfloor c\rfloor-8+i,\quad
W_i=\min(i+1,18-i),\quad w_i=W_i/90
\quad (0\le i\le17).
$$

各 $j_i$ 都在 $1,\ldots,k$ 内。由对称性和整数求和，
$\sum W_i=90$、$\sum W_i(2i-17)^2=5370$。因此

$$
14\le \sum_i w_i(j_i-c)^2=179/12+(1/2-\{c\})^2\le16 .
$$

记 $B(c)=\sum_i w_i\psi(f(j_i))$，$I=\int_9^{k-9} B(c)\,dc$。固定 $i,j$，等式 $j_i=j$ 要求 $c\in[j+8-i,j+9-i)$，与积分区间相交的长度至多为 1。因此 $I=\sum m_j\psi(f(j))$ 中的 $m_j\in[0,1]$，且 $\sum m_j=k-18$。由 $|\psi|\le1$ 得

$$
|S-I|\le\sum_{j=1}^k(1-m_j)=18 .
$$

当 $k=18$ 时区间长度为零，依然成立。

## 3. 处理向下跳跃的相位估计

对于 $0\le u\le1$，设

$$
L(u)=\min_{0\le j<18}\sum_iw_i\{(i-j)u\},\qquad E(u)=1-2L(u).
$$

给定相位 $v$，取 $j$ 使 $\{v+ju\}$ 最小。则每个
$\{v+iu\}-\{v+ju\}\in[0,1)$ 且与 $(i-j)u$ 模 1 同余，故该差值正是 $\{(i-j)u\}$。于是
$\sum_iw_i\{v+iu\}\ge L(u)$。把指标 $i$ 换成 $17-i$ 只改变相位与斜率符号，权重不变，故同一下界也适用于负斜率。对每一项的相反数使用此下界，再用 $\{v\}+\{-v\}\le1$，两种斜率的加权平均均至多为 $1-L(u)$。由此

$$
0\le E(u)\le1,\qquad
\left|\sum_iw_i\psi(v-iu)\right|\le E(u).
$$

特别地，整点处的取值按 $\psi(n)=-1$ 处理，没有把跳跃函数当作连续函数。

## 4. 曲率误差为什么左右不同

置 $u=c/f(c)$，$T_c(s)=f(c)-u(s-c)$，$M(c)=|f''(c+9)|$。窗口内每点 $s=j_i$ 满足 $|s-c|\le9$，且 $[c-9,c+9]\subseteq[0,k]$。因 $|f''|$ 递增，二阶 Taylor 公式给出

$$
0\le T_c(j_i)-f(j_i)\le M(c)(j_i-c)^2/2.
$$

积分后

$$
C=\int_9^{k-9} M(c)\,dc=f'(18)-f'(k)\le1 .
$$

只在 $v\ge w$ 时才使用 $\psi(v)-\psi(w)\le2(v-w)$，其依据是 $\lfloor v\rfloor\ge\lfloor w\rfloor$。取 $v=T_c(j_i)$、$w=f(j_i)$，结合第 2 节的二阶矩和第 3 节的相位估计，得到

$$
B(c)\ge -E(u)-16M(c).
$$

上界仅在 $t\ge128$ 时需要。记 $m(c)=|f''(c-9)|$。由 $c+9\le z$ 和 $c\le z$ 得

$$
\frac{M(c)}{m(c)}
=\left(1+\frac{36c}{t^2-(c+9)^2}\right)^{3/2}
\le (1+36\sqrt{2}/t)^{3/2}<2.
$$

最后一步只需检验 $(1+54/128)^3<4$。因此
$T_c(j_i)-f(j_i)\ge M(c)(j_i-c)^2/4$。
将切线向下平移 $81M(c)/2$ 得 $L_c$，则

$$
0\le f(j_i)-L_c(j_i)\le 81M(c)/2-M(c)(j_i-c)^2/4.
$$

这次取 $v=f(j_i)$、$w=L_c(j_i)$，得到
$B(c)\le E(u)+(81-14/2)M(c)=E(u)+74M(c)$。
这一步不能直接颠倒上一段所用的单边差分不等式。

## 5. 斜率积分及整数证书

代换 $u=c/\sqrt{t^2-c^2}$ 单调递增，其反函数为 $c=tu/\sqrt{1+u^2}$，$dc=t(1+u^2)^{-3/2}du$。积分端点落在 $[0,1]$ 内，利用 $E\ge0$ 得

$$
A=\int_9^{k-9}E(u(c))\,dc
\le t\int_0^1 E(u)(1+u^2)^{-3/2}\,du .
$$

窗口函数 $B$ 分段常值，$E$ 是有限个分段仿射函数的最大值，两者都有界且分段连续，上述换元可逐段进行。

对 $[0,1]$ 的分母不超过 $17$ 的既约分数排序，得到 $97$ 个点。相邻两点 $a/b<c/d$ 直接核对有 $bc-ad=1$、$b+d>17$。若整数 $p,q$ 满足 $q>0$、$a/b<p/q<c/d$，则

$$
q=d(bp-aq)+b(cq-dp)\ge d+b>17.
$$

故每个 $\lfloor(i-j)u\rfloor$ 在开区间上固定。因此 $E$ 在开区间上是若干仿射函数的最大值，为凸函数。任一端点处，分数部分的**实际值**至多为相应单侧极限，因为遇到整数时实际值为零。由此 $E$ 的端点实际值不低于内侧极限，故可直接使用两个实际端点连线作为上界。这个版本与先确定开区间取整值再取单侧极限的版本都给出有效的上界。

对每个端点 $a/b$，取非负余数并计算

$$
U(a,b)=90b-2\min_{0\le j<18}\sum_{i=0}^{17}W_i
   ((ia+18b-ja)\bmod b).
$$

因 $0\le a\le b$，取模前被除数非负。于是 $E(a/b)=U(a,b)/(90b)$，且 $U\ge0$。再用
$(1+v)^{3/2}\ge1+3v/2$（$v\ge0$，两侧平方即可），得到各小区间上所需积分的上界

$$
\frac{1}{bd}\cdot\frac{E(a/b)+E(c/d)}2\cdot
\frac{2b^2}{2b^2+3a^2}=
\frac{dU(a,b)+bU(c,d)}{90d^2(2b^2+3a^2)} .
$$

左侧依次为区间长度、弦的平均值和密度上界。每项扩大 $10^6$ 倍后用整数除法向上取整求和，96 项共 $153930$。本步可以用[独立复算](../checks/one_sided.py)和 [Angles.lean](../SquareFrame/Angles.lean) 中 `SF.Angles.certificate` 重算。故
$A\le153930t/10^6<31t/200$。

## 6. 合并

若 $k<18$，用 $|S|\le k$ 与误差 3 即得结论。若 $k\ge18$，由 $|S-I|\le18$ 与第 4、5 节有

$$
d(t)\ge t-3-18-A-16C\ge (169/200)t-37 .
$$

当 $t\ge128$ 时，

$$
d(t)\le t+3+18+A+74C\le (231/200)t+95 .
$$

当 $t<128$ 时 $k\le90$，故 $d(t)\le t+93$，足够。以上证明包含所有 $t>0$，无需大参数渐近符号。

## 7. Lean 验证范围

H 的总入口位于 [Estimates.lean](../SquareFrame/Estimates.lean) 的 `SF.disk_estimate`。其唯一假设是实数半径 $t>0$，结论直接给出首段的两个界。`SF.high_from_geometry` 是证明中间步骤，所需的 `WindowData` 在总入口由下表各引理构造。

| 文件 | 证明内容 | 主要定理（省略 `SF.`） |
|---|---|---|
| `High.lean` | 单边跳跃控制、任意相位及两种斜率 | `psi_jump`、`phase_abs` |
| `High.lean` | 18 个整数余数和的共同下界推出有理端点包络界 | `endpoint_sound` |
| `High.lean` | 相邻分数之间无小分母、端点实际值控制凸弦 | `farey_gap`、`envelope_chord` |
| `High.lean` | 18 点权重和、二阶矩、曲率对锯齿和的上下界 | `wt_sum`、`window_moment`、`window_lower`、`window_upper` |
| `Angles.lean` | 端点与相邻关系的有限证书，区间费用和 $153930$，对弦逐段积分和真实密度积分界 | `Angles.certificate`、`Angles.chain`、`Angles.angle_integral` |
| `Slope.lean` | 真实斜率函数的反向换元，包络的可积性及窗口积分上界 | `Angles.loc_substitution`、`Angles.slope` |
| `WindowMass.lean` | 窗口积分展开、各整数权重上界及总质量 | `window_mass` |
| `Curvature.lean` | 曲率可积性、积分界和窗口内切线偏差上下界 | `curvature_data` |
| `Octant.lean` | 圆盘容斥、面积、梯形偏差和末端修正 | `octCount`、`octArea`、`octTrapBound`、`octTailBound`、`high_arc` |
| `High.lean` | 剩余质量误差、圆盘余项和窗口逐点估计的积分合成 | `missing_mass`、`disk_remainder`、`high_from_geometry` |
| `Estimates.lean` | 合并上述结果，对一切正实数半径成立 | `disk_estimate` |

`Angles.certificate` 使用 `decide +kernel`。证书显式列出各端点的分子、分母、余数和下界以及右侧小区间的整数费用。Lean 检查每个下界不超过相应的 18 个余数和，检查每项费用足够、相邻分数的行列式与分母和、首尾位置及总和。因此不要求信任表格的生成过程，也不依赖外部 CSV。积分中的 $(1+x^2)^{3/2}$ 写作 $\sqrt{(1+x^2)^3}$。换元用从斜率到横坐标的单调可微函数，先在整个 $[0,1]$ 上积分，再由包络非负性取窗口子区间，从而无需在分数跳点上附加连续性假设。

H 和 E 的证明不使用 `native_decide`。这两项格点与积分结论没有涉及偏心方孔上的 Sobolev 空间，谱定理的变分前提需另行核对。
