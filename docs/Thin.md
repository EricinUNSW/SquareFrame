# 圆弧、四面墙及两种有限网格的复核

令外边长为 $x$，孔边长为 $y$，平均壁厚为 $a=(x-y)/2>0$。在单位外方形上，假设两坐标的孔心偏移满足 $|\delta_i|\le (1-y/x)/6$。放大后 $x|\delta_i|\le a/3$。两个方向的实际壁厚分别为 $u,v$ 和 $r,s$，各对之和为 $2a$，每个厚度均介于 $2a/3$ 和 $4a/3$。本文的 $r$ 仅指其中一个壁厚。谱阈值为 $\pi^2$，归一化面积为 $W=\pi a(a+y)$。

## 1. 圆弧求和 R

写 $f_u(t)=\sqrt{u^2-t^2}$，$A_u=\pi u^2/4$，$\varepsilon_u=\sqrt{2u}/6$，$R_u=\varepsilon_u/u$。对 $u>0$，有

$$
\sum_{n=1}^{\lfloor u\rfloor} f_u(n)\le A_u-u/2+\varepsilon_u.
$$

对 $u\ge1/2$，还有

$$
\sum_{i=0}^{\lfloor u-1/2\rfloor} f_u(i+1/2)\le A_u+\varepsilon_u .
$$

**证明。** 四分之一圆面积由单位半圆积分、偶性和换元得到。若 $0\le t\le t+1\le u$，记 $A=f_u(t),B=f_u(t+1)$。对 $z\in[0,1]$ 有

$$
f_u(t+z)^2-[(1-z)A+zB]^2=z(1-z)(1+(A-B)^2)\ge0 .
$$

因此完整单位区间上的积分至少为梯形面积。设最后一个网格点为 $\ell$，令 $e=u-\ell$。由

$$
f_u(u-ez)^2-z f_u(\ell)^2=e^2z(1-z)\ge0
$$

得到尾段积分至少为 $(2e/3)f_u(\ell)$，包括 $e=0$。当 $1/2-2e/3\le0$ 时尾差非正。否则用 $f_u(\ell)\le\sqrt{2ue}$ 及

$$
1-3\sqrt e+4e\sqrt e=(1+\sqrt e)(2\sqrt e-1)^2\ge0
$$

得尾差 $f_u(\ell)/2-\int_\ell^u f_u\le\varepsilon_u$。由梯形和相加，包含首尾两点的和至多为从首点起的积分加首点半权重与尾差。只有一个网格点时同样成立。整数网格去掉 $f_u(0)=u$，半整数网格用 $\int_0^{1/2} f_u\ge f_u(1/2)/2$，两式即得。

Lean 对应 $\texttt{arcArea, arcUnit, arcTail, arcTailErr, arcGrid, rInt, rHalf}$。证明直接使用实积分，尾差由因式分解控制，无需对圆弧末端求导。

## 2. 从矩形计数到 B1

给定切框变分不等式 B。对一角 $u\times v$，将半整数频率依序写为 $i+1/2,j+1/2$，其中 $i,j\ge0$ 为整数。逐行计数得

$$
 C(u,v)=\sum_{i=0}^{\lfloor u+1/2\rfloor-1}
 \left\lfloor (v/u)f_u(i+1/2)+1/2\right\rfloor .
$$

恰好在 $i+1/2=u$ 时该行贡献零。条带沿宽度的正整数频率从 1 开始，纵向频率从 0 开始，故

$$
 M(u,y)=\sum_{n=1}^{\lfloor u\rfloor}(1+\lfloor(y/u)f_u(n)\rfloor)
 \le \lfloor u\rfloor+y\,S_u,\qquad
 S_u=u^{-1}\sum_{n=1}^{\lfloor u\rfloor} f_u(n).
$$

这里所有等号边界都保留。对 $u\ge1$，由 R 得

$$
 C(u,v)\le\pi uv/4+v R_u+u/2+1/4,\qquad
 S_u\le\pi u/4-1/2+R_u .
$$

因 $u+v=2a$ 且 $u,v\ge2a/3$，由 $(u-2a/3)(v-2a/3)\ge0$ 得 $uv\ge8a^2/9$。因此

$$
 (R_u+R_v)^2\le2(R_u^2+R_v^2)
 =\frac19(1/u+1/v)=\frac{2a}{9uv}\le\frac1{4a}.
$$

每一对均有此界。当 $a\ge8$ 时所有宽度均大于 1。四角之和至多为
$\pi a^2+2a(R_u+R_v)+2a+1$，四条之和至多为
$\pi ay-2y+y(R_u+R_v+R_r+R_s)+4a$。于是

$$
 N-W\le 6a-2y+1+(a+y)/\sqrt a .
$$

若 $a\ge 8,\ y\ge4a$，使用 $\sqrt a\ge11/4$，右边至多 $1-2a/11<0$。若 $a\ge1000/6,\ 5y\ge16a$，使用 $\sqrt a\ge12$，右边至多 $1-a/20<0$。

Lean 对应 $\texttt{cornerRows, stripRows, pairRate, bOneBound, bOne, bTwo}$。其中 $\texttt{bOneBound}$ 明确以切框上界为前提。

## 3. 薄框的真实斜率与网格 T

若 $u<1$，则 $S_u=0<\pi u/4$。若 $u\ge1$，则 $R_u^2=1/(18u)<1/4$，仍有 $S_u<\pi u/4$。在真实宽度上，四角计数与四条放宽计数之和关于 $y$ 的斜率小于 $\pi a$。记该和在 $y=4a$ 处为 $V$。当 $y\ge4a$ 时，

$$
 N\le V+(S_u+S_v+S_r+S_s)(y-4a)\le V+\pi a(y-4a).
$$

因此只需 $V<5\pi a^2$。在放宽各个厚度之前完成这一步至关重要。

设 $0<a<8$，取 $k=1+\lfloor10a^2\rfloor\in\{1,\ldots,640\}$，则 $k-1\le10a^2<k$。对偏移比 $\eta=x|\delta_i|/a\in[0,1/3]$ 取 $h=\min(9,\lfloor30\eta\rfloor)$。此时 $h\le30\eta\le h+1$，包括 $\eta=1/3$ 的情形。于是

$$
 a(1-\eta)\le a(30-h)/30,\qquad a(1+\eta)\le a(31+h)/30 .
$$

两个方向独立选择区间，共 $10^2=100$ 种有序组合。T 中以 $\sqrt{k/10}$ 放宽 $a$，最宽的放宽值至多 $8\cdot40/30=32/3<11$。L 中将 $a$ 放宽至 $d/200$，其中 $1\le d\le859$，最宽的放宽值至多 $859/150<11$。两种网格的角块任一轴均只需正奇数 $1,3,\ldots,21$，条带取横向频率 $1,\ldots,11$ 足够。

若该格子的千分单位整数上界 $T$ 满足 $1000V\le T\le1570(k-1)$，则
$V\le15.7a^2<5\pi a^2$。特别在 $k=1$ 时，严格性仍来自 $a>0,\ \pi>3.14$。Lean 对应 $\texttt{stripRateLt, thinStep, thinAnchor}$。

## 4. 端点到整数运算的逐行核对

以下 $m,s,h,g$ 均为整数，$s>0$。用 $h,g$ 表示分母为 30 的放宽厚度分子。实际厚度 $u,v>0$ 满足 $900su^2\le mh^2,\ 900sv^2\le mg^2$。角块任意被计入的模式满足

$$
 \left(\frac{2i+1}{2u}\right)^2+\left(\frac{2j+1}{2v}\right)^2\le1
 \quad\Longrightarrow\quad
 900s((2i+1)^2g^2+(2j+1)^2h^2)\le4mh^2g^2 .
$$

得到 $\texttt{cornerGrid}$，同时用于 T 和 L。

横向频率 $1\le n\le u$ 满足 $R=mh^2-900sn^2\ge0$。在 L 中，设 $y^2\le J$ 且 $J$ 是正整数，则

$$
 ((y/u)f_u(n))^2mh^2
 \le Jmh^2(1-n^2/u^2)\le JR.
$$

因此纵向含零频的贡献至多是 $1+\lfloor\sqrt{\lfloor JR/(mh^2)\rfloor}\rfloor$。此即 $\texttt{stripGrid}$，用于 $m=d^2,s=40000$。

在 T 中 $m=k,s=10$，另有 $30u\le ah,\ sa^2\le m$。有

$$
 (4000(a/u)f_u(n))^2s h^2
 =16000000(sa^2h^2-sa^2h^2 n^2/u^2)\le16000000R .
$$

非负实数不超过实平方根时，必小于对应整数平方根加一。因此每行的千分单位贡献至多是 $1001+\lfloor\sqrt{\lfloor16000000R/(sh^2)\rfloor}\rfloor$。此即 $\texttt{anchorGrid}$。当根号为零时多放宽一单位，仍然安全。

以上三个整数比较在 Geom.lean 中对任意满足前提的输入证明，逐行接到 Grid.lean 的整数定义。它们不假定任何循环运行结果。全部格子的判定见 [GridPass.lean](../SquareFrame/GridPass.lean)，变分比较 B 的解析论证见[补证](Exception.md)。

## 5. 独立整数复算

[复核脚本](../checks/cross_wall.py)用两个区间序号 $h,g\in\{0,\ldots,9\}$ 标识偏移格。下列序号对应第 3 节的分区，区别于第 4 节的厚度分子。脚本对 T 的每一条带用整数二分夹住平方根，对 L 的每一条带直接计数允许的纵向非负整数。

- T 的 $640\cdot100=64000$ 格全部满足 $1570(k-1)-T\ge0$。在 $T>0$ 的格子上最小余量为 $1452$，由 $(k,h,g)=(7,9,9)$ 达到，单位为 $1/1000$。
- L 在 $0\le b<n\le440$ 的 $97020$ 对中，由填孔处理 $96957$ 对，另对 $(20,4)$ 使用独立的投影估计。余下 $62$ 对均通过宽度平方证书。写 $n=\lfloor x^2\rfloor,\ b=\lfloor y^2\rfloor,\ L=314159\max(9(n-b-1),5n)$，以 $B_0$ 表示放宽后的切框总数。$6200$ 格中 $L-3600000 B_0$ 的最小值为 $987516$，由 $(n,b,h,g)=(53,16,0,0)$ 达到。
