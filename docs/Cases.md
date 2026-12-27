# A strict bound at every threshold

Let $0<y<x$, $a=(x-y)/2$ and

$$
W=\frac{\pi}{4}(x^2-y^2)=\pi a(a+y).
$$

The outer and inner side lengths after dilation are $x$ and $y$. We count
modes at or below $\pi^2$ in these units. For the unit frame, $y=rx$ and
the same threshold is $\pi^2x^2$. In each coordinate the two wall widths
are $a\pm x|\delta_i|$. The hypothesis $|\delta_i|\le(1-r)/6$ gives
$x|\delta_i|\le a/3$. Thus both lists $\mathcal U=(u,v)$ and
$\mathcal V=(w,z)$ have sum $2a$, with entries in $[2a/3,4a/3]$ in
increasing order, allowing equality. We retain repeated entries.

## Arithmetic statement and cases

For integers $m\ge0$ let $I(m)=\lfloor\sqrt m\rfloor$ and set

$$
F(m)=\sum_{i=1}^{I(m)} I(m-i^2),\qquad D(t)=F(\lfloor t^2\rfloor).
$$

Each row counts the positive integers $j$ with $i^2+j^2\le m$.
Thus $F$ is nondecreasing and counts ordered pairs including the circle.
For a corner of dimensions $p,q$ and a strip of thickness $p$, put

$$
\begin{aligned}
C(p,q)&=\#\left\{(i,j)\ \middle|\ i,j\text{ positive odd},
  \ \frac{i^2}{4p^2}+\frac{j^2}{4q^2}\le1\right\},\\
M(p,y)&=\sum_{\ell=1}^{\lfloor p\rfloor}
  \left(1+\left\lfloor y\sqrt{1-\ell^2/p^2}\right\rfloor\right).
\end{aligned}
$$

The odd indices give the two mixed boundary frequencies. In each strip
the longitudinal index starts at zero, accounting for the $1$ even at
$\ell=p$. Each count is nondecreasing in both lengths.

**Claim.** Any real number $N$ satisfying the following three comparisons
obeys $N<W$. Here $\uplus$ concatenates lists.

$$
\begin{aligned}
\mathrm{A}\qquad &N\le D(x)-D(y),\\
\mathrm{B}\qquad &N\le
 \sum_{p\in\mathcal U,\ q\in\mathcal V} C(p,q)
 +\sum_{p\in\mathcal U\uplus\mathcal V} M(p,y),\\
\mathrm{G}\qquad &x^2\ge20,\quad y^2<5,\quad W\le12
 \quad\Longrightarrow\quad N\le11.
\end{aligned}
$$

[Analysis.md](Analysis.md) gives the analytic inputs for A and B and
the projection used in [the proof of G](Projection.md).
[Trial.lean](../SquareFrame/Trial.lean) combines them in `trial_bounds`.
We use G and the disk estimate H from [Disk.md](Disk.md) as given.
The following disjoint cases match `count_bound` in
[Scalar.lean](../SquareFrame/Scalar.lean). The identity $2a=x-y$ gives
$y\ge4a$ exactly when $3y\ge2x$.

| Geometry | Further conditions | Argument |
|---|---|---|
| $3y\ge2x$ | $a\ge8$ | B1, first range |
| $3y\ge2x$ | $0<a<8$ | T |
| $3y<2x$ | $x<21$ | L, with G for one pair |
| $3y<2x$ | $21\le x<1000$ | M |
| $3y<2x$ | $x\ge1000$, $13y\le8x$ | E and H, then A |
| $3y<2x$ | $x\ge1000$, $13y>8x$ | B1, second range |

## R. Two arc sums

Write $f_p(t)=\sqrt{p^2-t^2}$ for $0\le t\le p$,
$A_p=\pi p^2/4$, $\epsilon_p=\sqrt{2p}/6$ and $R_p=\epsilon_p/p$.
We need

$$
\begin{aligned}
\sum_{\ell=1}^{\lfloor p\rfloor} f_p(\ell)
 &\le A_p-p/2+\epsilon_p &&(p>0),\\
\sum_{i=0}^{\lfloor p-1/2\rfloor} f_p(i+1/2)
 &\le A_p+\epsilon_p &&(p\ge1/2).
\end{aligned}
$$

Start a unit grid at $0$ or $1/2$. Concavity of $f_p$ bounds each
complete trapezoid by the integral on its interval. For the last grid
point $l$ let $e=p-l$. On $0\le t\le1$ we have

$$
f_p(p-et)^2-t f_p(l)^2=e^2t(1-t)\ge0.
$$

Hence $\int_l^p f_p\ge(2e/3)f_p(l)$, also when $e=0$. The uncovered
half weight at $l$ costs at most

$$
f_p(l)/2-\int_l^p f_p
\le (1/2-2e/3)_+\sqrt{2pe}\le\epsilon_p.
$$

The last step follows from
$1-3\sqrt e+4e\sqrt e=(1+\sqrt e)(2\sqrt e-1)^2\ge0$.
The complete sum is therefore at most the integral from the first point
to $p$, plus half the first value and $\epsilon_p$. This includes the
single-point case. At the integer grid remove $f_p(0)=p$. At the other
grid use $\int_0^{1/2}f_p\ge f_p(1/2)/2$. The quarter-circle integral is
$A_p$, proving both estimates.

## B1. Summing over opposite walls

Define the relaxed strip count at fixed thickness by

$$
S_p=\frac1p\sum_{\ell=1}^{\lfloor p\rfloor} f_p(\ell),\qquad
\widetilde M(p,y)=\lfloor p\rfloor+y S_p\ge M(p,y).
$$

For $p\ge1$ the second arc sum applies to the corner rows. At the
abscissa $i+1/2\le p$ the row has
$\lfloor (q/p)f_p(i+1/2)+1/2\rfloor$ entries. At equality this is zero.
There are $\lfloor p+1/2\rfloor$ such rows. Bounding the floors by their
arguments and using R yields

$$
\begin{aligned}
C(p,q)&\le\pi pq/4+qR_p+p/2+1/4,\\
S_p&\le\pi p/4-1/2+R_p,\\
\widetilde M(p,y)&\le\pi py/4-y/2+yR_p+p.
\end{aligned}
$$

For each pair $(u,v)=(a-s,a+s)$ with $0\le s\le a/3$ we have
$uv\ge8a^2/9$. Since $R_p^2=1/(18p)$,

$$
(R_u+R_v)^2\le2(R_u^2+R_v^2)=\frac{2a}{9uv}\le\frac1{4a}.
$$

For $a\ge8$ all widths exceed one. The four corner bounds sum to at
most $\pi a^2+2a(R_u+R_v)+2a+1$. The four relaxed strip bounds sum to at
most $\pi ay-2y+y(R_u+R_v+R_w+R_z)+4a$. Using the pair estimate twice
in B gives

$$
N-W\le6a-2y+1+\frac{a+y}{\sqrt a}.
$$

The coefficient of $y$ is negative. For $a\ge8$ and $y\ge4a$, use
$\sqrt a\ge11/4$ to get $N-W\le1-2a/11<0$. For $a\ge1000/6$ and
$5y\ge16a$, use $\sqrt a\ge12$ to get $N-W\le1-a/20<0$.
These are `bOne` and `bTwo` in [Thin.lean](../SquareFrame/Thin.lean).

## A common partition for T and L

Write the opposite widths as $a(1-\eta),a(1+\eta)$.
For $0\le\eta\le1/3$ set $h=\min(9,\lfloor30\eta\rfloor)$.
Then $h\le30\eta\le h+1$, including $30\eta=10$.
Consequently the two widths are bounded term by term by $a L_h/30$,
where $L_h=(30-h,31+h)$. Use independent indices $h,g$ for the two
axes. Each of the 100 ordered cells has four corners from
$L_h\times L_g$ and four strips from $L_h\uplus L_g$.

In a cell, $H,J$ denote **integer numerators** in these lists.
Replacing $a$ by an upper bound $A$ gives lengths $AH/30,AJ/30$.
At the largest $A$ used below all widths are at most $8\cdot40/30<11$.
An admissible positive odd index is therefore at most $21$, and
$1\le\ell\le11$ covers every transverse strip row. Increasing the
dimensions can only add modes. The same monotonicity holds for
$\widetilde M$ since each existing summand increases weakly and new rows
have positive weight.

For nonnegative integral $c$ and positive integral $d$ we evaluate
$\lfloor\sqrt{c/d}\rfloor$ as $I(\lfloor c/d\rfloor)$. Its value $k$
is characterized by $k^2d\le c<(k+1)^2d$. This permits integer
arithmetic throughout. [Geom.lean](../SquareFrame/Geom.lean) proves the
row bounds and [Walls.lean](../SquareFrame/Walls.lean) combines them.

## T. Thin frames with $0<a<8$

Assume $y\ge4a$. At the **actual** widths, $S_p<\pi p/4$ for every
$p>0$. For $p<1$ the sum vanishes. For $p\ge1$ use B1's estimate of
$S_p$ and $R_p^2\le1/18<1/4$. The sum of all four slopes is therefore
less than $\pi a$. Write $V$ for the right side of B with $M$ replaced
by $\widetilde M$ and $y$ set to $4a$. Then

$$
N\le V+\pi a(y-4a),\qquad W=5\pi a^2+\pi a(y-4a).
$$

It suffices to check $V<5\pi a^2$. The slope comparison must precede
the enlargement of the widths, which increases their total.

Take $k=1+\lfloor10a^2\rfloor$ so $1\le k\le640$ and
$k-1\le10a^2<k$. Use $A=\sqrt{k/10}$ in the cell and replace the strip
length $4a$ by $4A$. In each cell initialize $T=0$ and add the following
integer contributions in units of $1/1000$.

* For each corner $H,J$ and each ordered pair of positive odd
  $i,j\le21$, add $1000$ if
  $2250(i^2J^2+j^2H^2)\le kH^2J^2$.
* For each strip $H$ and $1\le\ell\le11$ put
  $R=kH^2-9000\ell^2$. If $R\ge0$ add
  $1001+\lfloor\sqrt{1600000R/H^2}\rfloor$.

The first test clears the denominators of the corner inequality.
The second tests $\ell\le AH/30$. The enlarged relaxed row, multiplied
by $1000$, is

$$
1000+4000\sqrt{A^2-(30\ell/H)^2}
=1000+\sqrt{1600000R/H^2}.
$$

Rounding the radical down and adding one gives an upper bound even for
$R=0$. Thus $1000V\le T$. All $640\cdot100$ cells satisfy
$T\le1570(k-1)$. Among positive totals the smallest difference
$1570(k-1)-T$ is $1452$, attained at $(k,h,g)=(7,9,9)$.
Here three corner modes and two strip rows give
$T=3000+2\cdot2484=7968$. Hence

$$
V\le\frac{1570}{1000}(k-1)\le15.7a^2<5\pi a^2.
$$

The strict step uses $a>0$ and $\pi>3.14$, so it also covers $k=1$.

## Integer bounds for $3y\le2x$

Let $n=\lfloor x^2\rfloor$, $b=\lfloor y^2\rfloor$,
$P=314159$, $Q=100000$ and $B=4Q$. Here $B$ is the integer scale.
We have $D(x)=F(n)$, $D(y)=F(b)$ and
$9b\le9y^2\le4x^2<4(n+1)$. Since $P/Q<\pi$ and $x>y$,

$$
P(x^2-y^2)<BW.
$$

[Rational checks](../checks/rational.py) give a direct lower bound
for $\pi$ using $\pi/4=\arctan(1/2)+\arctan(1/3)$ and the first twelve
terms of each alternating series. [Floor.lean](../SquareFrame/Floor.lean)
uses a lower bound from Mathlib.

### L. The range $0<x<21$

If $b\ge n$, monotonicity and A give $N\le0<W$. For every
$0\le b<n\le440$ define

$$
U=B(F(n)-F(b)),\qquad L=P\max\{9(n-b-1),5n\}.
$$

We have $BN\le U$ by A. Also $x^2-y^2>n-b-1$ and
$x^2-y^2\ge5x^2/9\ge5n/9$, whence $L<9BW$.
For $96957$ of the $97020$ pairs, $9U\le L$ already gives $N<W$.
All pairs are tested, even if their floors cannot occur in this range.

For the other pairs suppose $W\le N$. Then
$P(x^2-y^2)<BW\le U$. At $(n,b)=(20,4)$ we have
$F(20)-F(4)=13-1=12$, so $W\le12$. Now $x^2\ge20$ and $y^2<5$
trigger G. It gives $N\le11$, whereas $W>15\pi/4>11$.

For each of the remaining $62$ pairs, $Pn\ge U$ and we choose

$$
d=I(10000n)+1-I\left(\left\lfloor\frac{10000(Pn-U)}{P}\right\rfloor\right).
$$

The checks verify $1\le d\le859$ and the certificate

$$
(10000U+Pd^2)^2\le40000n(Pd)^2.
$$

Only the verified bounds on $d$ are needed. Taking the nonnegative
square roots and using $\sqrt n\le x$ gives
$10000U+Pd^2\le200xPd$. Combining this with
$P(x^2-y^2)<U$ gives $(100x-d)^2<(100y)^2$.
Thus $200a=100(x-y)<d$.

Use $A=d/200$ in the common partition and bound the strip length by
$\sqrt{b+1}$. The greatest width is at most $859\cdot40/6000<6$.
Form the integer $B_0$ by adding the following unscaled counts.

* For each corner $H,J$ and ordered positive odd $i,j\le21$ add one
  if $3000^2(i^2J^2+j^2H^2)\le d^2H^2J^2$.
* For each strip $H$ and $1\le\ell\le11$ with $6000\ell\le dH$ add
  $1+\lfloor\sqrt{(b+1)(1-(6000\ell/(dH))^2)}\rfloor$.

These are the counts at widths $dH/6000$, so B gives $N\le B_0$.
All $62\cdot100$ cells satisfy $9BB_0\le L$. The smallest difference
$L-9BB_0$ is $987516$ at $(n,b,h,g)=(53,16,0,0)$, with $d=329$
and $B_0=28$. Consequently $9BN\le L<9BW$, a contradiction.

[Grid.lean](../SquareFrame/Grid.lean) implements both grids.
`boxI` takes $(m,s,\mathrm{level})=(k,10,0)$ for T and
$(d^2,40000,b+1)$ for L, with $A^2=m/s$. The zero level selects the
relaxed computation in thousandths. A positive level selects the squared
strip length for the ordinary count.

### M. The range $21\le x<1000$

It suffices to verify, for every $441\le n<10^6$ and
$0\le9b\le4(n+1)$,

$$
BF(n)+P(b+1)\le Pn+BF(b).
$$

Indeed $BN\le B(F(n)-F(b))\le P(n-b-1)<P(x^2-y^2)<BW$.

[Disk.lean](../SquareFrame/Disk.lean) covers $[0,10^6)$ by consecutive
integer blocks $[l,h)$, starting with $l=0$ and setting

$$
h=\min\left\{10^6,\ l+\max\left(1,
\left\lfloor\frac{I(l)-45}{5}\right\rfloor\right)\right\}.
$$

At entry keep an upper bound $V$ for $P(j+1)-BF(j)$ over
$0\le j\le\lfloor4l/9\rfloor$. Initially $V=P$ since $F(0)=0$.
Set $i=\lfloor4l/9\rfloor+1$ and $J=\lfloor4h/9\rfloor$.
If $i\le J$, replace $V$ by $\max(V,P(J+1)-BF(i))$.
Monotonicity of $F$ makes this an upper bound through $J$.
Natural subtraction may truncate a negative candidate to zero, which
does not affect the maximum since $V\ge P$.

With the **updated** $V$, test $BF(h-1)+V\le Pl$ whenever $h>441$.
For every target $n$ in the block we have $n+1\le h$ and hence $b\le J$.
It follows that

$$
BF(n)+P(b+1)-BF(b)\le BF(h-1)+V\le Pl\le Pn.
$$

Advance to $l=h$. The check must reach $10^6$ within $15000$ steps.
It uses $14770$ blocks and covers $999559$ target values of $n$.

[reverse_middle.py](../checks/reverse_middle.py) checks the same region
in the opposite order. It constructs all jumps of $F$ by a divisor sieve
and independently by enumerating $1\le i\le j$, doubling off-diagonal
pairs. For fixed $b$ the allowed $n$ start at
$\max(441,\lceil9b/4\rceil-1)$ and end at $999999$.
As $b$ decreases, maintain the minimum of $P n-BF(n)$ on this expanding
interval. Subtract $P(b+1)-BF(b)$ to get the least slack at that $b$.
The two orders of summation give $222222956439$ pairs.
The smallest slack is $15834$ at $(586,259)$, where
$F(586)=441$ and $F(259)=185$.

## E and H. The unbounded range

For clarity, the finite arithmetic behind the coefficient of $t$ in H
is as follows. [Disk.md](Disk.md) proves the reduction to E and the
curvature estimates. With $W_i=\min(i+1,18-i)$ for $0\le i<18$, put

$$
E(u)=1-\frac{2}{90}\min_{0\le j<18}
\sum_{i=0}^{17}W_i\{(i-j)u\},
$$

where braces denote fractional part. For a reduced endpoint $p/q$ put

$$
U(p,q)=90q-2\min_{0\le j<18}
\sum_{i=0}^{17}W_i\bigl((i-j)p\bmod q\bigr).
$$

The residues lie in $[0,q)$ and $E(p/q)=U(p,q)/(90q)$.
Sort all reduced fractions in $[0,1]$ with denominator at most $17$.
The $97$ endpoints give $96$ gaps. For each adjacent $a/b<c/d$
check $bc-ad=1$ and $b+d>17$. Any interior fraction $p/q$ would have
$q=d(bp-aq)+b(cq-dp)\ge b+d$, so no floor of $(i-j)u$ changes in the
open gap. The maximum of the resulting affine functions is convex.
At an endpoint each fractional part is at most its inward limit, so the
chord between actual endpoint values bounds $E$ from above.

Since $E\ge0$, the density $(1+u^2)^{-3/2}$ can be bounded on the gap
by $2b^2/(2b^2+3a^2)$. Multiply this by the chord integral, which is
the mean endpoint height times $1/(bd)$. The sum of the separately
rounded contributions is

$$
\sum_{\text{gaps}}\left\lceil
\frac{10^6\bigl(dU(a,b)+bU(c,d)\bigr)}
     {90d^2(2b^2+3a^2)}
\right\rceil=153930<155000.
$$

Thus the integral in E is bounded by $31/200$.
[Angles.lean](../SquareFrame/Angles.lean) checks the integer certificate
with `decide +kernel`. [one_sided.py](../checks/one_sided.py)
independently checks both inward limits and the table entries.

For every $t>0$ the resulting estimate H in
[Estimates.lean](../SquareFrame/Estimates.lean) is

$$
\frac{169}{200}t-37\le d(t)=\frac{\pi t^2}{4}-D(t)
\le\frac{231}{200}t+95.
$$

If $x\ge1000$ and $13y\le8x$, A yields

$$
W-N\ge d(x)-d(y)
\ge\left(\frac{169}{200}-\frac{231}{200}\frac8{13}\right)x-132
\ge\frac{29}{13}>0.
$$

For the remaining range $x\ge1000$ and $8x/13\le y\le2x/3$,
the upper bound on $y$ gives $a\ge x/6\ge1000/6$.
The lower bound gives $5y\ge8(x-y)=16a$. The second range of B1
applies. This completes the proof of the claim.

## From the bound to the eigenvalue inequality

The minimum of the right sides of A and B, further restricted to at most
$11$ whenever G applies, satisfies all three comparisons by construction.
This proves `cap_lt` in [Main.lean](../SquareFrame/Main.lean).
For an eigenvalue $\lambda_k$, take $x=\sqrt{\lambda_k}/\pi$ and $y=rx$.
Including equality at the threshold gives

$$
k\le N<W=\frac{\lambda_k(1-r^2)}{4\pi}.
$$

This gives the strict inequality at every position in a repeated
eigenvalue. The analytic realization is described in [Analysis.md](Analysis.md).

## Reproducing the finite checks

From the repository root run `python -B verify.py --arithmetic-only`.
[certificates.py](../checks/certificates.py) checks T, L, both the block
and pointwise versions of M, and the rational slopes in E.
[cross_wall.py](../checks/cross_wall.py) recomputes T and L by sorting
the smallest parameters admitting each corner mode and comparing
consecutive squares for the strip bounds.

[Core.lean](../SquareFrame/Core.lean) exposes the three Boolean checks
for T, L and M as hypotheses of `strict_polya_from_checks`.
[GridPass.lean](../SquareFrame/GridPass.lean) and
[Middle.lean](../SquareFrame/Middle.lean) discharge them by
`native_decide`, which adds trust in compiled evaluation.
[Dirichlet.lean](../SquareFrame/Dirichlet.lean) applies those results.
The Python calculations provide independent checks and are outside the
Lean proof.
