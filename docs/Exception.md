# 变分比较与唯一例外的单段证明

本文详述[正文](SquareFrame.pdf)第 2、6、10 页的分析论证。从计数界过渡到变分下确界时，须固定临界频率选取的子方形。所有常数都是精确有理数。文末列出纸笔论证和 Lean 定理之间的分界。

## 1. 计数的变分解释

取 $Q=(-1/2,1/2)^2$，$0<r<1$，$K=\delta+[-r/2,r/2]^2$，$\Omega=Q\setminus K$。本节及以下变分比较和例外估计均允许 $|\delta_i|\le(1-r)/6$。内外边界之间的距离至少为 $(1-r)/3>0$。因此框是有界多边形 Lipschitz 域，凹角也允许。两条边界均取 Dirichlet 条件。能量形式为 $q(f)=\int|\nabla f|^2$，形式域为 $H^1_0(\Omega)$。

以下应用经典的 Rellich 紧嵌入、非负闭二次型的谱定理及矩形上的一维 Fourier 基。对所用的各域，形式范数就是 $H^1$ 范数，形式域在 $H^1$ 中闭且在 $L^2$ 中稠密，嵌入 $L^2$ 紧。矩形上指定固定边的情形用迹为零定义闭子空间。记本征函数正交归一系为 $e_i$。对形式域中的 $f$，

$$
 \|f\|_2^2=\sum_i |\langle f,e_i\rangle|^2,\qquad
 q(f)=\sum_i \lambda_i |\langle f,e_i\rangle|^2.
$$

因而包含等号的计数 $N(E)$ 等于所有满足 $q(f)\le E\|f\|_2^2$ 的线性试探空间的最大维数。低模态张成空间达到此维数。反向看，低模态系数全零的非零向量只含严格高于 $E$ 的频率，故在任一这样的试探空间上，提取低模态系数的线性映射单射。以下一律按重数计数。

令 $x>0$，$y=rx$，$a=(x-y)/2$。把域放大 $x$ 倍后，平方范数变为原来的 $x^2$ 倍，能量不变。因此原阈值 $\pi^2x^2$ 对应放大域阈值 $\pi^2$。

## 2. 填孔 A 与切框 B

取框和孔内部在放大后阈值以下的两个 Dirichlet 空间，分别补零到外正方形后相加。对每个空间，可先对紧支光滑函数补零，再取 $H^1$ 极限，故补零与弱梯度相容。两函数及两梯度分别支撑在几乎处处不交的区域，范数平方和能量均可加。于是二者直和的维数不超过外方形低模态数。外方形和孔的相应频率平方分别为 $\pi^2(m^2+n^2)/x^2$ 和 $\pi^2(m^2+n^2)/y^2$，其中 $m,n\ge1$，从而

$$
 N+D(y)\le D(x).
$$

将框沿方孔各边的延长线分成四个角块与四个边条。限制到各开矩形的映射合起来单射，平方范数和能量分别求和后仍为原值，因为分割线的平面测度为零。由紧支光滑逼近和矩形迹算子的连续性，固定边的迹仍为零。放弃切口配对只扩张容许空间。每一块切口均有自然 Neumann 条件。若某向量在每块低模态上的系数均为零，则每块的能量减去 $\pi^2$ 倍平方范数非负，任何非零块的这项差均严格为正。求和即排除了非零向量。故所有块的低模态总数是框的上界。

沿一条长度 $u$ 的边，在两端固定、两端自由及一端固定一端自由时，频率依次为 $n\pi/u$（$n\ge1$）、$n\pi/u$（$n\ge0$）、$(2j+1)\pi/(2u)$（$j\ge0$）。由正弦、余弦系的张量积得到矩形基。角块的两轴均为第三类。边条的厚度方向为第一类，长度方向为第二类，故

$$
 C(u,v)=\#\{(i,j)\in(2\mathbb N+1)^2:i^2/(4u^2)+j^2/(4v^2)\le1\},
\quad M(u,y)=\sum_{n=1}^{\lfloor u\rfloor}(1+\lfloor y\sqrt{1-n^2/u^2}\rfloor)
$$

其中 $\mathbb N$ 从零起。对四角和四条逐项相加即得 B。这里的 $1$ 计入长度方向的零模态。

## 3. 例外 G 的单段估计

回到单位外正方形，令 $s=x^2$。只考虑

$$
 20\le s,\quad sr^2<5,\quad W=\frac\pi4(s-sr^2)\le12.
$$

则 $W>15\pi/4>11$，且 $s(1-r^2)\le48/\pi<382/25$，故 $s<507/25$。令

$$
 z=s-20,\qquad \rho=\frac{12}{25}+\frac{z}{25}=\frac{s-8}{25},
 \qquad \alpha=\rho(2\rho-\tfrac12)-\frac{361}{2000}.
$$

有 $0\le z<7/25$，$12/25\le\rho<1/2$。由 $\rho+12/25\le1$ 得
$\rho^2\le(12/25)^2+z/25$，因此

$$
 s(1-\rho^2)\ge20(1-(12/25)^2)-z/20>382/25\ge s(1-r^2).
$$

这保证了以实际孔心为中心、边长 $\rho$ 的子方形 $K'$ 落在孔内。由 $r>\rho\ge12/25$ 得 $|\delta_i|\le(1-r)/6<13/150<1/10$。关键余量在整个区间上统一为

$$
 20+5\alpha-s
 =\frac{403}{2000}-\frac{179}{250}z+\frac{2}{125}z^2
 > \frac{51}{50000}>0.
$$

设 $V$ 是框上任意满足 $q(f)/\pi^2\le s\|f\|^2$ 的线性试探空间。外方形基为

$$
 \phi_{mn}(\xi,\eta)=2\sin(m\pi(\xi+1/2))\sin(n\pi(\eta+1/2)).
$$

按 $m=1,2,3,4$ 分组，$m^2+n^2<20$ 的正整数对数依次为 $4,3,3,1$。恰等于 $20$ 的两对为 $(2,4),(4,2)$，更高层至少为 $25$。现取一个补零后正交于前 11 个模态的 $f\in V$，令 $w=A\phi_{24}+B\phi_{42}$ 为其在第 20 层的投影，$L=\|w\|^2=A^2+B^2$。这两项的平移号数相同，故同时去掉两个负号不会影响平方质量。

### 子方形上的 Gram 矩阵

记 $J_u=[u-\rho/2,u+\rho/2]$。对 $m=2,4$ 直接积分得

$$
 I_m(u)=\int_{J_u}2\sin^2(m\pi t)\,dt
 =\rho-\frac{\cos(2m\pi u)\sin(m\pi\rho)}{m\pi}.
$$

利用 $0\le\sin(2\pi\rho)=\sin(\pi-2\pi\rho)\le\pi-2\pi\rho$，得到 $I_2(u)\ge2\rho-1/2$。同样，由 $|\sin(4\pi\rho)|=|\sin(2\pi-4\pi\rho)|\le2\pi-4\pi\rho$ 得 $I_4(u)\ge2\rho-1/2$。若 $|u|\le1/16$，还可利用 $\cos(8\pi u)\ge0$ 和 $\sin(4\pi\rho)\le0$ 得到较强的 $I_4(u)\ge\rho$。交叉积分为

$$
 J(u)=\int_{J_u}2\sin(2\pi t)\sin(4\pi t)\,dt
 =\frac{\cos(2\pi u)\sin(\pi\rho)}{\pi}
 -\frac{\cos(6\pi u)\sin(3\pi\rho)}{3\pi}.
$$

所以 $|J(u)|\le4/(3\pi)$。令 $u=\delta_1,\ v=\delta_2$，由逐项积分

$$
 \int_{K'} |w|^2 =
 I_2(u)I_4(v) A^2+2 J(u)J(v)AB+I_4(u)I_2(v) B^2.
$$

若 $|u|,|v|$ 均不超过 $1/16$，两对角元都至少为 $\rho(2\rho-1/2)$。非对角元绝对值不超过 $16/(9\pi^2)<361/2000$，最后一步用 $\pi>3.141592$。

若有一个坐标的绝对值超过 $1/16$，不妨设为 $u$。由 $1/16\le|u|\le1/10$ 得

$$
 |\cos(6\pi u)|=\left|\sin(\pi/2-6\pi|u|)\right|
 \le \left|\pi/2-6\pi|u|\right|\le\pi/8<1/2.
$$

于是 $|J(u)|\le7/(6\pi)$，从而 $|J(u)J(v)|\le14/(9\pi^2)<4/25$。两对角元都至少为 $(2\rho-1/2)^2$。这一界的损失满足

$$
 \rho(2\rho-1/2)-(2\rho-1/2)^2
 =(1/2-\rho)(2\rho-1/2)\le1/100.
$$

因为 $1/100+4/25<361/2000$，交叉项的新估计足以补偿这一损失。两种情况下均由 $2|AB|\le A^2+B^2$ 得子方形上的质量至少为 $\alpha L$。

### 投影、谱隙与维数

令 $w_o=1_{Q\setminus K'}w$。因 $f$ 在孔内为零，

$$
 L=\langle f,w\rangle=\langle f,w_o\rangle,\qquad
 \|w_o\|^2=L-\int_{K'}|w|^2\le(1-\alpha)L.
$$

柯西不等式给出 $L^2\le(1-\alpha)L\|f\|^2$。取 $L=0$ 时直接得到 $L\le(1-\alpha)\|f\|^2$，取 $L>0$ 时可除以 $L$ 得同一式。由外方形谱展开，

$$
 s\|f\|^2\ge q(f)/\pi^2
 \ge20L+25(\|f\|^2-L)\ge(20+5\alpha)\|f\|^2.
$$

结合严格余量可知 $f=0$。故提取 11 个低模态的线性映射在 $V$ 上单射，$\dim V\le11$，从而 $N\le11<W$。全程未对偏心孔使用反射对称性。

## 4. 取谱阈值与 Lean 证明范围

一旦对所有 $x>0$ 完成 $N(\pi^2x^2)<\pi x^2(1-r^2)/4$，取 $x=\sqrt{\lambda_k}/\pi$ 即可。外方形上的 Poincaré 不等式及补零保证 $\lambda_k>0$。计数含等号，故即使该层有重数也有 $k\le N(\lambda_k)$，由此得 $\lambda_k>4\pi k/(1-r^2)$。

[Exception.lean](../SquareFrame/Exception.lean) 给出如下可检查的 Lean 结果。

- sfDiag_formula、sfCross_formula、sfMass_formula 与 sfGram_lower 从实际的一维、二维迭代积分推到小偏移时的二次型下界。sfCross_outer、sfDiag_four_any 和 sfGram_wide 进一步处理至少一个坐标偏移较大的情况，保留相同的质量下界。
- exception_geometry 与 exception_mass 证明子方形边长、偏移所需常数和质量下界。sfModes_bounded、sfLowCount、sfModeGap 核对 11 个低模态、20 层及 25 层间隔。
- sfProjection、sfCoord_dim、exception_dim 从实内积空间中的投影恒等式、补零单射和 Fourier 谱隙假设推出维数界。这里的投影恒等式需要把纸笔证明中的 $w_o$ 取为 Lean 里的向量。
- fill_dim 和 cut_dim 证明抽象变分比较中的线性代数步骤，分别要求补零的能量恒等式、切块的能量分解以及相应的高频正性。

本模块使用的数学库公理限于 propext、Classical.choice 和 Quot.sound。具体域上的 Sobolev 空间、迹、补零、Fourier 展开、谱离散性及其与上述抽象输入的对应仍由第 1 至 3 节的纸笔论证承担。模块没有把这些解析论证声明为 Lean 公理。

## 5. 有限维试探空间的接口

[Trial.lean](../SquareFrame/Trial.lean) 把上述比较接到同一个 $k$ 维试探空间。以实际的前 $k$ 个正交归一特征函数为基，振幅向量 $t$ 属于 $\mathbb R^k$，在 $x=\sqrt{\lambda_k}/\pi$ 处取 $\mu_i=\lambda_i/\pi^2$，则 $\mu_i\le x^2$。除以 $\pi^2$ 后扣除阈值的能量恰为

$$
 \mathrm{trialQ}(t)=\sum_{i=1}^k (\mu_i-x^2)t_i^2.
$$

- TrialFill 中孔的基由单位正方形正交归一基换元到孔内，振幅不再额外乘 $1/r$。此时能量不变，平方范数乘 $r^2$，故第 $(m,n)$ 项的系数正是 $m^2+n^2-y^2$。HoleModes 的索引采用程序中定义的正整数格点，数组从零起，实际频率索引各加一。外方形能量空间可取 $H^1_0(Q)$。
- TrialCut 中每块的空间可取相应混合边界形式域，截取映射取函数限制，局部能量均按同一单位扣除阈值。trialPieces_total 在 Lean 中把八个有限坐标维数的总和转换到边条、角块公式。若在单位域内取各块，长度换成原尺度，每个谱阈值仍对应放大后矩形上的 $\pi^2$。
- TrialProjection 中环境空间可取 $L^2(Q)$，两单位向量取第 20 层基，遮罩取乘以 $1_{K'}$ 的算子。因子方形在孔内，补零向量和遮罩后的任意向量正交。遮罩为正交投影，其作用在两模态组合上的平方范数为 sfMass。对低 11 项为零的向量，谱隙估计由第 3 节的 Fourier 展开给出。

`SF.trial_bounds` 在上述输入下同时推出 A、B 和 Exceptional，即分别得到 $k\le D(x)-D(y)$、八块总计数上界、例外区间 $k\le11$。原始输入中并未预设这三个维数结论。仍须用前文的解析事实构造具体试探数据。

## 6. 从无穷 Fourier 级数构造有限投影

[Fourier.lean](../SquareFrame/Fourier.lean) 在第 5 节之前增加了一层推导。`SF.FourierTrial.toTrial` 从外方形及八块的实 Hilbert 基、质量恒等式和加权能量级数等数据，构造第 5 节的三个接口。选取各块的基时须按第 2 节的边界条件和频率编号。所有基都用从零起算的二重自然数作索引。

### 一般的严格正性

对任一实 Hilbert 基 $B$ 和向量 $f$，令 $c_j=\langle f,B_j\rangle$。由数学库中 Hilbert 基的内积展开，Lean 得到 $\sum_j c_j^2=\|f\|^2$。给定收敛恒等式 $\sum_j\omega_j c_j^2=Q$，逐项相减得

$$
 Q-a\|f\|^2=\sum_j(\omega_j-a)c_j^2.
$$

若包含所有 $\omega_j\le a$ 的有限表上系数全为零，右侧逐项非负。若 $f\ne0$，Parseval 恒等式保证某一项系数非零，该项必严格为正。由此得到 `fourier_positive`。这里使用收敛级数的和，完全保留与阈值相等的模态。

外方形低频表直接取 $m^2+n^2\le\lfloor x^2\rfloor$。对例外估计另取 $m^2+n^2\le19$ 的 11 项。其余模态中，只有 $(2,4),(4,2)$ 的权重低于 25，这两项权重均为 20。对它们各加上 $5c_j^2$，逐项与 $25c_j^2$ 比较，再求和即得 `fourier_gap` 的结论 $Q+5L\ge25\|f\|^2$。

对长宽 $u,v>0$ 的任一块和 $a,b\ge0$，`fourier_ellipse` 证明

$$
 (a/u)^2+(b/v)^2\le1
 \quad\Longleftrightarrow\quad
 a\le u,\qquad b\le(v/u)\sqrt{u^2-a^2}.
$$

代入角块的 $(i+1/2,j+1/2)$ 和条带的 $(i+1,j)$，再用取整的等价关系，得到八个与实际行计数完全对应的有限表。通过与相同基数的有限序号集建立双射，Lean 显式构造了低模态坐标映射。

### 输入与解析边界

令 $M(t)=\sum_i t_i^2$、$A(t)=\sum_i\mu_i t_i^2$，其中 $\mu_i\le x^2$。令 $H(h)=\sum_{m,n}(m^2+n^2)h_{mn}^2$，求和限于孔的低模态。`FourierOuter` 要求联合补零映射 $J$ 在单位外方形上满足

$$
 \|J(t,h)\|^2=M(t)+(y/x)^2M(h),\qquad
 \sum_j\omega_j|\langle J(t,h),B_j\rangle|^2=A(t)+H(h)
$$

以及第 5 节所述的子方形遮罩恒等式。第一式推出 $J$ 单射。两式相减时用 $x^2(y/x)^2=y^2$，得到填孔的能量恒等式。取 $h=0$ 则得到框单独补零的投影输入。

`FourierCut` 要求在放大后的矩形上给出限制映射 $T_i$ 和实 Hilbert 基 $B_{ij}$，使得

$$
 \sum_i\|T_i t\|^2=x^2 M(t),\qquad
 Q_i(t)=\sum_j\omega_{ij}|\langle T_i t,B_{ij}\rangle|^2,\qquad
 \sum_iQ_i(t)=A(t).
$$

第一式保证限制映射合起来单射。局部有限投影只作用在 $T_i$ 的像空间上，因而仅需试探向量的加权级数收敛。能量级数的收敛在 Lean 中用 HasSum 声明，不能由任意 $L^2$ 向量的平方可和性单独推出。

这些输入的具体实例仍依赖第 1 至 3 节的域、特征函数、补零、限制、矩形基完备性及形式能量展开。Lean 的证明给出了它们到有限试探数据的推导。它没有在具体 Sobolev 空间上构造上述实例。该模块的 17 个定理均只使用 propext、Classical.choice、Quot.sound。

## 7. 由弱本征方程推导能量展开

本稿将第 6 节的两个能量级数条件进一步化简。在 [Form.lean](../SquareFrame/Form.lean) 中，$E$ 是实内积空间，具有 $L^2$ 基 $B_j$，$H$ 是完备的形式空间。设 $\iota:H\to E$ 为线性单射，$b_j\in H$ 满足 $\iota b_j=B_j$，$\omega_j\ge0$，并且对所有 $v\in H$，

$$
\langle v,b_j\rangle_H=(1+\omega_j)\langle\iota v,B_j\rangle_E .
$$

则 $b_j/\sqrt{1+\omega_j}$ 在 $H$ 中正交归一。若 $v$ 正交于全体归一化向量，则 $\iota v$ 正交于全部 $B_j$，故 $\iota v=0$，由单射性得 $v=0$。所以它们组成 $H$ 的 Hilbert 基。两个空间的 Parseval 级数相减，得到

$$
\sum_j \omega_j|\langle\iota v,B_j\rangle_E|^2=\|v\|_H^2-\|\iota v\|_E^2 .
$$

`weak_form_basis` 和 `weak_form_energy` 完成以上证明，`FormExpansion.energy` 把等式接到 `WeakOuter.fourier` 与 `WeakCut.fourier`。因此 [Dirichlet.lean](../SquareFrame/Dirichlet.lean) 中的两个主入口只要求表述弱方程及映射等式所需的解析数据。具体域上由矩形分部积分验证弱方程的步骤见正文第 10 页。

另可将第 3 节的子方形固定在临界频率处。由 $x_0^2<20+5\alpha(x_0^2)$，对 $x_0$ 的某个邻域内的 $t$ 有 $t^2<20+5\alpha(x_0^2)$。几何参数不变，原投影仍然适用。[Margin.lean](../SquareFrame/Margin.lean) 中的 `stable_exception` 实现此步。[Variational.lean](../SquareFrame/Variational.lean) 进一步说明所有 $k$ 维试探阈值用同一个正数与临界值隔开，故无需下确界取到的假设。
