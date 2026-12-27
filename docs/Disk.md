# Counting positive lattice points in a disk

For a real radius $t>0$, let $D(t)$ count **ordered** pairs of positive integers $(m,n)$ with $m^2+n^2\le t^2$. We include points on the circle and exclude both axes. Write $d(t)=\pi t^2/4-D(t)$.

**Theorem H.** For every $t>0$,

$$
\boxed{\frac{169}{200}t-37\ \le\ d(t)\ \le\ \frac{231}{200}t+95.}
$$

This is [`SF.disk_estimate`](../SquareFrame/Estimates.lean). The proof separates the linear term $t$ from a sum of fractional parts. A moving average over 18 points lets us replace the circular arc locally by straight lines. A finite calculation over rational slopes bounds the integrated contribution of these lines by $31t/200$. A separate curvature estimate controls the cost of replacing the arc.

## 1. From the disk to a sum of fractional parts

Put $f(s)=\sqrt{t^2-s^2}$ for $0\le s\le t$, $z=t/\sqrt{2}$ and $k=\lfloor z\rfloor$. Every point of the quarter disk has at least one coordinate at most $z$. The overlap of the two corresponding regions is the full square $[0,z]^2$. It contains exactly $k^2$ pairs with positive integer coordinates. Inclusion and exclusion for counts and areas give

$$
D(t)=2\sum_{j=1}^k\lfloor f(j)\rfloor-k^2,
\qquad
\frac{\pi t^2}{4}=2\int_0^z f(s)\,ds-z^2.
$$

Define the trapezoidal sum and its doubled error by

$$
T=\frac t2+\sum_{j=1}^k f(j)-\frac{f(k)}2,
\qquad
R=2\left(\int_0^k f(s)\,ds-T\right).
$$

For $k=0$ both quantities are zero. On $[0,z]$ we have $f'(s)=-s/f(s)\in[-1,0]$ and $f''(s)=-t^2/f(s)^3<0$. On each full unit interval the chord lies below the graph and the left tangent lies above it. Hence

$$
\begin{aligned}
0 &\le 2\int_j^{j+1}f(s)\,ds-f(j)-f(j+1)\\
  &\le f'(j)-\bigl(f(j+1)-f(j)\bigr)
   \le f'(j)-f'(j+1).
\end{aligned}
$$

Summing gives $0\le R\le f'(0)-f'(k)\le1$. Since $f(z)=z$, the same derivative bounds give $0\le f(s)-s\le2(z-s)$ on $[k,z]$. Thus

$$
0\le J=2\int_k^z(f(s)-s)\,ds\le2(z-k)^2\le2,
\qquad 0\le f(k)-k\le2.
$$

Write $\{v\}=v-\lfloor v\rfloor$, $\psi(v)=2\{v\}-1$ and $S=\sum_{j=1}^k\psi(f(j))$. In particular $\psi(n)=-1$ at each integer $n$. Subtracting the count from the area gives

$$
d(t)-t-S=R+J+k-f(k),\qquad -2\le d(t)-t-S\le3.
$$

We will use $|d(t)-t-S|\le3$. If $k<18$, the bound $|S|\le k$ already implies both sides of H. If $t<128$, then $k\le90$ and $d(t)\le t+93$, which proves the upper bound. We now assume $k\ge18$ and need the upper bound only when $t\ge128$.

## 2. How the windows cover the sum

For each real $c\in[9,k-9]$ and $i=0,\ldots,17$ put

$$
j_i=\lfloor c\rfloor-8+i,\qquad
W_i=\min(i+1,18-i),\qquad w_i=W_i/90.
$$

Then $1\le j_i\le k$ and $|j_i-c|\le9$. The weights satisfy $W_i=W_{17-i}$, $\sum_i W_i=90$ and $\sum_i W_i(2i-17)^2=5370$. Their weighted mean index is $17/2$, so

$$
14\le \sum_i w_i(j_i-c)^2
=\frac{179}{12}+\left(\frac12-\{c\}\right)^2\le16.
$$

Define

$$
B(c)=\sum_i w_i\psi(f(j_i)),\qquad I=\int_9^{k-9}B(c)\,dc.
$$

For fixed $i,j$, the equality $j_i=j$ holds precisely when $c\in[j+8-i,j+9-i)$ within the integration interval. That intersection has length at most one. Thus $I=\sum_{j=1}^k m_j\psi(f(j))$ with $0\le m_j\le \sum_i w_i=1$. Integrating the constant sum of the weights gives $\sum_j m_j=k-18$. Consequently

$$
|S-I|\le\sum_{j=1}^k (1-m_j)=18.
$$

The right endpoint of the integration interval has measure zero. For $k=18$ the entire interval has measure zero and the same estimate holds.

## 3. A uniform bound for a line of given slope

For $0\le u\le1$ define

$$
L(u)=\min_{0\le j<18}\sum_{i=0}^{17}w_i\{(i-j)u\},
\qquad E(u)=1-2L(u).
$$

For any real phase $v$, choose $j$ minimizing $\{v+ju\}$. Then $\{v+iu\}-\{v+ju\}$ lies in $[0,1)$ and is congruent to $(i-j)u$ modulo one. It therefore equals $\{(i-j)u\}$, even in a tie. This gives $\sum_i w_i\{v+iu\}\ge L(u)$. Reversing the indices replaces $v+iu$ by $(v+17u)-iu$ and leaves the weights unchanged. The lower bound holds for either sign of the slope.

Apply this lower bound to the negatives of the arguments and use $\{x\}+\{-x\}\le1$. The original average of fractional parts is at most $1-L(u)$. Thus $0\le L(u)\le1/2$ and

$$
0\le E(u)\le1,\qquad
\left|\sum_i w_i\psi(v-iu)\right|\le E(u).
$$

## 4. Comparing the arc with two parallel lines

For each window set

$$
u=u(c)=\frac{c}{f(c)},\qquad T_c(s)=f(c)-u(s-c),\qquad
M=M(c)=|f''(c+9)|.
$$

Since $[c-9,c+9]\subseteq[0,k]\subseteq[0,z]$, we have $0\le u\le1$. The function $|f''|$ is increasing there. Taylor's theorem gives

$$
0\le T_c(j_i)-f(j_i)\le\frac M2(j_i-c)^2.
$$

The total curvature contribution satisfies

$$
C=\int_9^{k-9}M(c)\,dc=f'(18)-f'(k)\le1.
$$

The jump direction of $\psi$ matters. For $v\ge w$, monotonicity of the floor gives

$$
\psi(v)-\psi(w)=2(v-w)-2(\lfloor v\rfloor-\lfloor w\rfloor)\le2(v-w).
$$

Use $v=T_c(j_i)$ and $w=f(j_i)$. The tangent samples have the form $v_0-iu$ for a common phase $v_0=f(c)+u(8+\{c\})$. The line bound and the upper second moment bound yield

$$
B(c)\ge -E(u)-M\sum_i w_i(j_i-c)^2\ge-E(u)-16M.
$$

For the other direction suppose $t\ge128$ and put $m=|f''(c-9)|$. Since $c\le z$ and $c+9\le z$,

$$
\frac{M}{m}
=\left(1+\frac{36c}{t^2-(c+9)^2}\right)^{3/2}
\le\left(1+\frac{36\sqrt2}{t}\right)^{3/2}<2.
$$

The last inequality follows from $\sqrt2<3/2$ and $(1+54/128)^3<4$. The lower Taylor bound now gives $T_c(j_i)-f(j_i)\ge M(j_i-c)^2/4$. Shift the tangent down to $P_c=T_c-81M/2$. Because $|j_i-c|\le9$, we have

$$
0\le f(j_i)-P_c(j_i)\le\frac{81M}{2}-\frac M4(j_i-c)^2.
$$

This time use $v=f(j_i)$ and $w=P_c(j_i)$ in the jump inequality. The shift changes only the phase. With the lower second moment bound we obtain

$$
B(c)\le E(u)+81M-\frac M2\sum_i w_i(j_i-c)^2\le E(u)+74M.
$$

## 5. Integrating over slopes

The increasing map $u=c/f(c)$ sends $[0,z]$ onto $[0,1]$. Its inverse and the derivative of its inverse are

$$
c=\frac{tu}{\sqrt{1+u^2}},\qquad
\frac{dc}{du}=\frac{t}{(1+u^2)^{3/2}}.
$$

The function $B$ is piecewise constant. The function $E$ is a finite maximum of bounded piecewise affine functions on $[0,1]$. In particular both are integrable on their respective intervals. By nonnegativity we can enlarge the interval before substituting, with

$$
A=\int_9^{k-9} E(u(c))\,dc
\le\int_0^z E(u(c))\,dc
=t\int_0^1\frac{E(u)}{(1+u^2)^{3/2}}\,du.
$$

We prove the following bound for the last integral.

**Lemma E.**

$$
\int_0^1\frac{E(u)}{(1+u^2)^{3/2}}\,du
\le\frac{153930}{10^6}<\frac{31}{200}.
$$

### Chords at the actual endpoint values

Sort all reduced fractions in $[0,1]$ of denominator at most $17$. There are $97$ points, starting with $0/1$ and ending with $1/1$. The finite check below verifies $bc-ad=1$ and $b+d>17$ for every consecutive pair $a/b<c/d$. Indeed, if $a/b<p/q<c/d$ with integers $p,q$ and $q>0$, then

$$
q=d(bp-aq)+b(cq-dp)\ge d+b>17.
$$

Hence every floor $\lfloor(i-j)u\rfloor$ is constant on the open gap. This applies to negative differences as well, since an integer crossing for $i\ne j$ would have denominator at most $|i-j|\le17$.

On the open gap $E$ is the maximum over $j$ of the affine functions $1-2\sum_i w_i\{(i-j)u\}$, so it is convex. At either endpoint the actual fractional part equals its inward limit unless the argument is an integer. In that case its value is zero and its inward limit is zero or one. Thus each affine function extended by its inward limit is bounded above at the endpoint by its actual value there. Taking the maximum preserves this inequality. The chord between the **actual** endpoint heights of $E$ therefore bounds $E$ from above throughout the closed gap.

### Exact endpoint heights and rounding

Use least nonnegative residues and set

$$
\begin{aligned}
m(p,q)&=\min_{0\le j<18}\sum_{i=0}^{17}W_i\bigl((i-j)p\bmod q\bigr),\\
U(p,q)&=90q-2m(p,q),\qquad E(p/q)=\frac{U(p,q)}{90q}.
\end{aligned}
$$

The Lean calculation adds $18q$ to $(i-j)p$ before taking the remainder, so the subtraction in natural numbers is exact. For $v\ge0$, squaring both sides gives $(1+v)^{3/2}\ge1+3v/2$, since the difference of the squares is $3v^2/4+v^3$. Therefore on our gap the density is at most $2b^2/(2b^2+3a^2)$. Multiplying this by the integral of the nonnegative chord gives the bound

$$
\begin{aligned}
H_{a,b,c,d}
&=\frac{1}{bd}\cdot\frac{E(a/b)+E(c/d)}{2}
  \cdot\frac{2b^2}{2b^2+3a^2}\\
&=\frac{dU(a,b)+bU(c,d)}{90d^2(2b^2+3a^2)}.
\end{aligned}
$$

Here $1/(bd)$ is the gap length. Rounding **each** contribution upward gives

$$
\sum_{\text{96 gaps}}\left\lceil10^6H_{a,b,c,d}\right\rceil=153930.
$$

For example, the first gap has endpoints $0/1$ and $1/17$ with $U(0,1)=90$ and $U(1,17)=390$. Its contribution is $\lceil 10^6\cdot1920/52020\rceil=36909$.

The full calculation can be reproduced with the following short Python program. The division for each ceiling uses positive integers.

```python
from fractions import Fraction
from itertools import pairwise

grid = sorted({Fraction(p, q) for q in range(1, 18) for p in range(q + 1)})
weights = [min(i + 1, 18 - i) for i in range(18)]

def U(p, q):
    m = min(sum(w * (((i - j) * p) % q) for i, w in enumerate(weights))
            for j in range(18))
    return 90 * q - 2 * m

total = 0
for left, right in pairwise(grid):
    a, b = left.as_integer_ratio()
    c, d = right.as_integer_ratio()
    if b * c - a * d != 1 or b + d <= 17:
        raise ValueError((left, right))
    num = 10**6 * (d * U(a, b) + b * U(c, d))
    den = 90 * d**2 * (2 * b**2 + 3 * a**2)
    total += (num + den - 1) // den
print(len(grid) - 1, total)  # 96 153930
```

Dividing the sum by $10^6$ proves Lemma E and yields $A\le31t/200$.

## 6. Combining the bounds

Integrating the two estimates for $B(c)$ gives $I\ge-A-16C$ for $k\ge18$ and $I\le A+74C$ when also $t\ge128$. From $|d(t)-t-S|\le3$, $|S-I|\le18$ and $C\le1$ we obtain

$$
\begin{aligned}
d(t)&\ge t-3-18-A-16C\ge\frac{169}{200}t-37,\\
d(t)&\le t+3+18+A+74C\le\frac{231}{200}t+95.
\end{aligned}
$$

The elementary bounds in Section 1 cover the remaining radii. This proves H.

For the application in [`SF.count_bound`](../SquareFrame/Scalar.lean), take $x\ge1000$ and $0<y\le8x/13$. Then

$$
d(x)-d(y)\ge
\left(\frac{169}{200}-\frac{231}{200}\frac8{13}\right)x-132
\ge\frac{29}{13}>0.
$$

Equivalently, $D(x)-D(y)<\pi(x^2-y^2)/4$.

## 7. Formal proof and independent check

[`SF.disk_estimate`](../SquareFrame/Estimates.lean) assumes only $t>0$. It constructs the data required by `SF.high_arc` using Lebesgue measure on the window interval. Array index $i$ in the Lean sum over the arc represents the positive coordinate $i+1$.

| Step | Lean source and declarations in namespace `SF` |
|---|---|
| Count and defect | [Disk](../SquareFrame/Disk.lean) `mem_pts`, `card_pts` and [Floor](../SquareFrame/Floor.lean) `D`, `defect` |
| Diagonal split and endpoint errors | [Octant](../SquareFrame/Octant.lean) `octCount`, `octArea`, `octTrapBound`, `octTailBound`, `high_arc` |
| Integrated weights | [WindowMass](../SquareFrame/WindowMass.lean) `window_mass` |
| Phases, moments and the two line comparisons | [High](../SquareFrame/High.lean) `phase_abs`, `window_moment`, `psi_jump`, `window_lower`, `window_upper` |
| Tangent and curvature estimates | [Curvature](../SquareFrame/Curvature.lean) `tangentNorm`, `curvature_data` |
| Rational endpoints and chords | [High](../SquareFrame/High.lean) `endpoint_sound`, `farey_gap`, `envelope_chord` |
| Certificate and integral | [Angles](../SquareFrame/Angles.lean) `Angles.certificate`, `Angles.chain`, `Angles.angle_integral` |
| Change of variables | [Slope](../SquareFrame/Slope.lean) `Angles.loc_substitution`, `Angles.slope` |
| Final inequalities | [High](../SquareFrame/High.lean) `disk_remainder`, `missing_mass`, `high_from_geometry` and [Estimates](../SquareFrame/Estimates.lean) `disk_estimate` |

The formal proof of the tangent estimates in Section 4 uses the algebraic identity

$$
\bigl(T_c(s)-f(s)\bigr)f(c)\bigl(t^2-cs+f(c)f(s)\bigr)=t^2(s-c)^2.
$$

For $s\in[c-9,c+9]$ the factor multiplying the tangent error lies between $2f(c+9)^3$ and $2f(c-9)^3$. These bounds follow from monotonicity of $f$ and $(c-9)^2\le cs\le(c+9)^2$. They yield the same inequalities as Taylor's theorem.

The proof of `SF.Angles.certificate` uses `decide +kernel`. Each table row supplies a fraction, a common lower bound on its 18 residue sums and an integer upper bound on the scaled integral over the next gap. The last row ends the chain. The proof checks these inequalities, adjacency, both endpoints and the total. Neither H nor E depends on `native_decide` or on a Python calculation.

For an independent comparison, run `python -O -B checks/one_sided.py` from the repository root. [The script](../checks/one_sided.py) rebuilds the grid and enumerates all phases $h/q$ for $0\le h<q$ at every reduced slope $p/q$. The phase of a jump is $-ip/q$ modulo one. Since $p$ is coprime to $q$ and $q\le17$, the sample indices give every residue class modulo $q$. It checks 1,136 phases and $96\cdot18^2\cdot2=62{,}208$ inward limits of individual fractional parts. It then compares all four fields of every Lean row with the independently computed values.
