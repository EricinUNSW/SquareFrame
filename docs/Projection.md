# The exceptional pair and a bound for the twelfth eigenvalue

Use the geometry and notation of [Analysis](Analysis.md) and [Cases](Cases.md).
Set $s=x^2$ and $y=rx$. Count eigenvalues **including** the threshold
$\pi^2s$. Only the floor pair $(\lfloor s\rfloor,\lfloor y^2\rfloor)=(20,4)$
escapes both elementary low-frequency tests. Comparison A gives
$N\le F(20)-F(4)=12$. It suffices to prove the following stronger implication.

$$
\mathrm{G}\qquad s\ge20,\quad sr^2<5,\quad W=\pi s(1-r^2)/4\le12
\quad\Longrightarrow\quad N\le11.
$$

Indeed $W>15\pi/4>11$ under these hypotheses.

## Fitting a smaller square inside the hole

We have $s(1-r^2)\le48/\pi<382/25$ and $s<507/25$. Write $z=s-20$ and take
the closed square $K_\rho$ centered at $\delta$ with **side length**
$\rho=(12+z)/25$. Thus $0\le z<7/25$ and $12/25\le\rho<1/2$.
Since $\rho^2\le (12/25)^2+z/25$,

$$
s(1-\rho^2)
\ge 20(1-(12/25)^2)-z/20
>382/25>s(1-r^2).
$$

For the first bound, the loss coefficient is at most
$20/25+144/625-1+7/625<1/20$.
In particular $\rho<r$ and $|\delta_i|\le(1-r)/6<13/150<1/10$.

## Uniform mass on two modes

There are eleven positive ordered pairs of squared length below 20.
The unit square modes of weight 20 are just $\phi_{24},\phi_{42}$.
All remaining weights are at least 25. Write $w=A\phi_{24}+B\phi_{42}$
using the real normalized basis from [Analysis](Analysis.md).
After dropping a common minus sign, separation of variables gives

$$
\begin{aligned}
I_m(v)&=\int_{v-\rho/2}^{v+\rho/2}2\sin^2(m\pi t)\,dt
=\rho-\frac{\cos(2m\pi v)\sin(m\pi\rho)}{m\pi},\\
J(v)&=\int_{v-\rho/2}^{v+\rho/2}2\sin(2\pi t)\sin(4\pi t)\,dt\\
&=\frac{\cos(2\pi v)\sin(\pi\rho)}{\pi}
-\frac{\cos(6\pi v)\sin(3\pi\rho)}{3\pi}.
\end{aligned}
$$

The diagonal entries of the mass matrix on $K_\rho$ are
$I_2(\delta_1)I_4(\delta_2)$ and the same product with axes exchanged.
Its off-diagonal entry is $J(\delta_1)J(\delta_2)$.
Put $h=2\rho-1/2$. For $m=2,4$ the sine in $I_m$ vanishes at $\rho=1/2$,
so the mean value theorem gives $|\sin(m\pi\rho)|\le m\pi(1/2-\rho)$ and hence $I_m\ge h$. Also $|J|\le4/(3\pi)$.

* When both offsets have absolute value at most $1/16$,
  $\cos(8\pi v)\ge0$ and $\sin(4\pi\rho)\le0$ give $I_4\ge\rho$.
  The diagonal is at least $\rho h$ and the off-diagonal has absolute
  value at most $16/(9\pi^2)<361/2000$.
* Otherwise one coordinate satisfies $1/16<|v|\le1/10$.
  Then $\bigl|6\pi|v|-\pi/2\bigr|\le\pi/8<1/2$, so $|\cos(6\pi v)|\le1/2$.
  This improves that factor to $|J(v)|\le7/(6\pi)$.
  The off-diagonal has absolute value at most $14/(9\pi^2)<4/25$.
  Each diagonal is at least $h^2$, and $\rho h-h^2=h(1/2-\rho)\le1/100$.

Thus $2|AB|\le A^2+B^2$ yields in both cases

$$
\int_{K_\rho}|w|^2\ge\alpha\|w\|_2^2,\qquad
\alpha=\rho(2\rho-1/2)-361/2000.
$$

The second case matters. At $s=20$, $r=49/100$ and $\delta=(2/25,0)$
the geometry is allowed but $I_4(2/25)<\rho$.
See [Boundary.lean](../SquareFrame/Boundary.lean) and
[the rational checks](../checks/rational.py).

## Gap and strictness

If a trial space below or at the threshold has dimension at least twelve,
there is a nonzero member whose extension by zero $u$ has all eleven
lower Fourier coordinates equal to zero. Let $w$ be its orthogonal projection onto weight 20. As $u$
vanishes on $K_\rho$,

$$
\|w\|_2^2=\langle u,1_{Q\setminus K_\rho}w\rangle
\le\|u\|_2\sqrt{1-\alpha}\,\|w\|_2 .
$$

Consequently $\|w\|_2^2\le(1-\alpha)\|u\|_2^2$, also for $w=0$.
The energy expansion now gives

$$
s\|u\|_2^2\ge q_Q(u)/\pi^2
\ge25\|u\|_2^2-5\|w\|_2^2\ge(20+5\alpha)\|u\|_2^2 .
$$

But the following gap is positive, since $z<7/25$.

$$
20+5\alpha-s=\frac{403}{2000}-\frac{179}{250}z+\frac{2}{125}z^2
>\frac{51}{50000}.
$$

This proves G. See [Exception.lean](../SquareFrame/Exception.lean).

## A test at the change of branch

Whenever $r\ge12/25$ in the stated offset range, take the fixed side
$\rho=12/25$. The mass calculation needs only this side and
$|\delta_i|\le1/10$. We have $\alpha=403/10000$. Applying the same
eleven-coordinate argument to the first twelve eigenfunctions gives

$$
\boxed{\lambda_{12}\ge(40403/2000)\pi^2.}
$$

This bound does not require $W\le12$ or any of the three compiled
evaluations. See `SF.twelfth_lower` in [Margin.lean](../SquareFrame/Margin.lean).

For a concrete reason to freeze the square, take $\delta=0$ and
$r^2=1-12/(5\pi)$. Then $W=3s/5$. Throughout $20\le s\le20.001$ the
two disk floors are 20 and 4. Each corner contributes one mode and
each strip two, so both A and B give exactly 12. The extra arithmetic
cap of 11 applies only at the left endpoint. Thus this cap jumps
upward immediately to the right, even though the fixed square
still excludes dimension twelve. [threshold.py](../checks/threshold.py)
checks the interval inequalities with exact rational bounds for $\pi$.
The right-neighborhood proof of `SF.stable_exception` uses the fixed
square at the original frequency. No continuity of the arithmetic cap
is assumed.
