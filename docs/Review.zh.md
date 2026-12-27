# 方孔正方形域的严格 Pólya 不等式 · 数学复审记录

[返回首页](../README.md) · [11 页中文证明](SquareFrame.pdf) · [证明源文件](SquareFrame.tex) · [精确算术结果](../records/arithmetic.log) · [逐定理公理清单](../records/theorems.json)

## 结论与边界

本次复审未发现会推翻下述命题的缺口。交付的是一份**计算机辅助数学证明**。书面证明负责把具体 Dirichlet 问题接到抽象假设，Lean 检查其后的推导，三项大规模判定另依赖编译求值。复审包含 AI 辅助的交叉检查，未经过独立人类同行评审。对优先权、偏移界是否最优均不作断言。

取 $0<r<1$，在开正方形 $Q=(-1/2,1/2)^2$ 中挖去边平行的闭方孔 $K=\delta+[-r/2,r/2]^2$。令 $\Omega=Q\setminus K$，内外边界均取齐次 Dirichlet 条件。对每个坐标允许 $|\delta_i|\le(1-r)/6$。按重数从一开始非降排列特征值，则

$$
\lambda_k(\Omega)>\frac{4\pi k}{1-r^2}\qquad(k\ge1).
$$

第二稿所用的每轴偏移界 $(1-r)/10$ 因而被覆盖，见 [`SF.original_offset`](../SquareFrame/Dirichlet.lean)。本结论不涵盖旋转的内方孔或任意平移。新的定量推论是，在同一偏移条件下，

$$
r\ge12/25 \quad\Longrightarrow\quad \lambda_{12}\ge(40403/2000)\pi^2.
$$

这条下界只用外方形谱、孔内质量和谱隙。其 [Lean 证明](../SquareFrame/Margin.lean) 不依赖三项大规模判定。

## 从哪里检查主证明

1. **第 1、2、10 页，域与算子。** 内外边界间距至少为 $(1-r)/3$。Lean 用乘积空间的最大坐标距离描述方形，用二维 Lebesgue 测度求面积，能量仍取欧氏梯度。具体域上采用通常的闭形式、自伴算子、紧嵌入和极小极大原理。填孔时两个空间分别补零，切框时只限制函数。切口两侧可以独立取迹，切下的函数无须满足法向导数为零。边条纵向的零频必须保留。详见[中文分析补证](Exception.md)与[逐项实现说明](Analysis.md)。
2. **第 3 至 5 页，四面壁厚与有限判定。** 先在实际壁厚下比较边条和对长度的斜率，再对壁厚分区放宽。若交换这两步，放宽后的四壁总厚度可能变大。两轴分区分别覆盖绝对偏移比的闭区间 $[0,1/3]$，末格含右端。见[薄框补证](Thin.md)和[各分支的整数公式](Cases.md)。
3. **第 6 页，唯一例外。** 令 $s=x^2,\ y=rx$。低频判定余下的取整对是 $(\lfloor s\rfloor,\lfloor y^2\rfloor)=(20,4)$。在 $s\ge20,\ y^2<5,\ W=\pi(s-y^2)/4\le12$ 时，11 个低坐标、权重 20 的两个模态和下一层 25 给出维数上限 11。子方形的**边长**为 $\rho=(s-8)/25$。取 $z=s-20$，投影排除阈值超过当前 $s$ 的量严格大于 $51/50000$。见[投影估计](Projection.md)。
4. **第 7 至 9 页，无界范围。** 格点计数包含圆周，排除两条坐标轴。18 点窗口估计控制的是加权平均的绝对值。斜率跳点取实际值，用两侧极限验证弦仍为上界。代入 $x\ge1000,\ y\le8x/13$，两个圆盘误差相减至少为 $29/13$。见[中文格点补证](High.md)和[英文推导](Disk.md)。
5. **第 9、10 页，严格性。** 所有谱计数都含等号。在 $x=\sqrt{\lambda_k}/\pi$ 处一定有 $k\le N$，故 $N<W$ 覆盖每个重数位置。另一路证明用所有 $k$ 维试探空间的最大 Rayleigh 商取下确界。须先得到共同右邻域，逐个空间严格大于临界值不足以推出下确界严格大于临界值。

## 书面证明勘误

原第三稿第 8 页在相邻分数的恒等式里漏写了一个 $p$。对 $a/b<p/q<c'/d$ 和 $bc'-ad=1$，正确公式为

$$
q=d(bp-aq)+b(c'q-dp)\ge d+b.
$$

两项括号内都是正整数。新版已补上该因子。[`SF.farey_gap`](../SquareFrame/High.lean) 使用的正整数差一直为 $pb-aq$ 和 $c'q-pd$。同时，窗口上界明确作用于平均值的绝对值，取整边界的处理见[英文格点推导](Disk.md)。

## 两个容易误判的边界

**极端偏移。** $r=49/100,\ \delta=(2/25,0),\ s=20$ 符合放宽后的条件，但 $I_4(2/25)<\rho$。把小偏移证明中的 $I_4\ge\rho$ 套到整个区域会出错。新估计在某轴超过 $1/16$ 时利用该轴交叉项更小来补回对角损失。见 [`SF.outer_example`](../SquareFrame/Boundary.lean)。

**上界跳变。** 取 $\delta=0,\ r^2=1-12/(5\pi)$。在 $20\le s\le20.001$ 区间内，填孔与切框上界都等于 12。因 $W=3s/5$，额外的 11 上界只在左端触发。算术上界向右立刻升到 12。这个例子排除了直接沿用上界右连续性的论法。固定左端选取的子方形后，投影估计一直排除 $s<20.2015$ 下的 12 维低能空间。见[区间核算](../checks/threshold.py)、[固定投影](../SquareFrame/Margin.lean)和[下确界证明](../SquareFrame/Variational.lean)。

## 可逐个复现的数字

| 项目 | 扫描范围或独立方法 | 核验结果 |
|---|---|---|
| T | [角块进入阈值与边条整数二分](../checks/cross_wall.py)，两轴有序分区共 64,000 格 | 非零总数的最小余量 $1452/1000$，位于 $(7,9,9)$ |
| L | 97,020 对，填孔解决 96,957 对，62 对进入 6,200 个分区 | 最小分区余量 $987516/3600000$，余下唯一例外 $(20,4)$ 由投影解决 |
| M | [正向分块](../checks/certificates.py) 14,770 块，[逆向检查](../checks/reverse_middle.py)固定内半径取外半径区间最小值 | 覆盖 222,222,956,439 对取整值，最小余量 $15834/400000$，位于 $(586,259)$ |
| E | [单侧极限和有理端点](../checks/one_sided.py)，97 个节点、96 段、62,208 次单侧分量检查 | 逐段向上取整合计 $153930/10^6<31/200$，与 Lean 表逐项一致 |

M 的覆盖数来自分块和区间最小值，未逐对执行两千多亿次循环。E 的 18 个候选相位允许重复，独立检查会合并重合相位。T、L、M 的算术使用整数，涉及 $\pi$ 的辅助界见[有理数核查](../checks/rational.py)。

还做了两项[故意改错的测试](../tests/Negative.py)，可运行 `python -I -B -O tests/Negative.py` 复现。第一段斜率上界末位由 36909 改成 36910 后，端点表比对失败。把 $F(586)$ 增加 1 后，逆向检查在 $(586,259)$ 报出余量 $-384166$。两项改动只发生在内存中。

## Lean 究竟验证了什么

- [`SF.frame_area`](../SquareFrame/Domain.lean) 直接证明集合面积。`SF.disk_estimate` 对任意实半径 $t>0$ 给出双侧界。两者无具体 PDE 假设。
- [`SF.HasWeakData`](../SquareFrame/Core.lean) 要求正的非降谱列，以及每个谱序号相应的 Hilbert 基、补零和限制映射、能量与质量恒等式、弱方程及子方形投影。书面分析逐项构造这些对象。实际 Sobolev 空间和 Laplace 算子到这些输入的构造尚未写成 Lean 实例。
- [`SF.strict_polya_from_checks`](../SquareFrame/Core.lean) 把 T、L、M 显式列作布尔等式前提。[`SF.strict_polya_area`](../SquareFrame/Dirichlet.lean) 已消去这三个前提，保留解析输入。具体类型可直接读[核心测试](../tests/Kernel.lean)和[完整测试](../tests/Full.lean)。
- 核心目标检查 193 条公开定理，至多使用标准公理。完整目标检查 216 条，其中 201 条至多用 `propext`、`Classical.choice`、`Quot.sound`，15 条直接或间接依赖 [T、L](../SquareFrame/GridPass.lean) 和 [M](../SquareFrame/Middle.lean) 中至少一项编译判定。逐条签名和公理见[核心记录](../records/core-axioms.log)及[完整记录](../records/axioms.log)。`leanchecker` 在已导入环境下重放本项目声明，仍使用 Lean 内核并保留编译求值的信任。

## 本机复算

在仓库根目录用 Python 3.10 或以上版本执行。首行只需标准库。后续步骤需要 Git 和由 elan 管理的 Lean 4.32.1，首次获取 Mathlib 需要联网。

```sh
python -B verify.py --hashes --arithmetic-only
lake exe cache get
python -B verify.py --kernel-only
python -B verify.py --replay
```

本次 Windows 复算使用锁定版本的本地依赖检出，附加 `--packages-dir PATH`。在没有本项目编译缓存的副本中重建，复用的是已有的 Lean 工具链和依赖。机器与依赖版本见[构建记录](../records/build.log)。[工作流](../.github/workflows/check.yml)供 GitHub 托管环境复跑，本地记录不代表云端执行结果。

若发现问题，请给出精确参数、最早失效的不等式或声明、运行命令和可复现证据。参见[复核指南](../CONTRIBUTING.md)。
