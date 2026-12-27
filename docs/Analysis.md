# From the Dirichlet Laplacian to the Lean hypotheses

This note gives the **paper proof** of `HasWeakData` in
[Core.lean](../SquareFrame/Core.lean) for the actual Dirichlet eigenvalues.
Lean checks the geometric statements in [Domain.lean](../SquareFrame/Domain.lean)
and the implications from the abstract data. The Sobolev spaces, their maps and
the concrete Fourier bases below remain outside Lean.

## The domain and the trial space

Let $0<r<1$, $|\delta_i|\le (1-r)/6$ for both coordinates, and set

$$
Q=(-1/2,1/2)^2,\qquad K=\delta+[-r/2,r/2]^2,\qquad \Omega=Q\setminus K.
$$

This is `frame r δ₁ δ₂`. It has area $1-r^2$ and the two boundaries are at
least $(1-r)/3$ apart. The resulting bounded polygon is Lipschitz, including
at the reentrant corners. The max metric of the Lean product realizes the
two squares as balls. The product measure is planar Lebesgue measure.
Use real $L^2$ spaces with Lebesgue measure and the
Euclidean energy $q_R(f)=\int_R |\nabla f|^2$ on each region $R$.

On $\Omega$ the form domain $H^1_0(\Omega)$ imposes Dirichlet conditions on
both boundaries. The densely defined closed form determines a self-adjoint
operator. Poincaré's inequality gives strict positivity and the Rellich
compact embedding gives compact resolvent. List its eigenvalues $\lambda_i$ in
nondecreasing order with multiplicity, starting at one. These give the first
two clauses of `HasWeakData` for `ev`, whose value at zero is unused.

Fix $k\ge1$. Take the first $k$ real orthonormal eigenfunctions and put
$e=\lambda_k$. More generally, take any $k$-dimensional subspace of
$H^1_0(\Omega)$ and let $e$ be its maximum Rayleigh quotient. In either case
choose an $L^2$-orthonormal basis diagonalizing the energy on the subspace.
Write $f_t$ for the linear combination with coefficients $t$ and set

$$
x=\sqrt e/\pi,\qquad y=rx,\qquad
\|f_t\|_2^2=M(t)=\sum_i t_i^2,\qquad
q_\Omega(f_t)/\pi^2=A(t)=\sum_i\mu_i t_i^2.
$$

Then $e>0$ and $\mu_i\le x^2$. For the eigenfunction choice,
$\mu_i=\lambda_{i+1}/\pi^2$ for $0\le i<k$, as in `energies` in
[Spectrum.lean](../SquareFrame/Spectrum.lean).

## The common rectangle argument

For each open rectangle $R$ below take $E=L^2(R)$ and let $H$ consist of
the $H^1(R)$ functions with zero trace on the designated Dirichlet sides.
The trace theorem makes this a closed subspace of $H^1(R)$. The inner product

$$
\langle v,w\rangle_H=\langle v,w\rangle_E+
\pi^{-2}\int_R\nabla v\cdot\nabla w
$$

gives an equivalent complete norm. The natural inclusion $\iota$ into $E$
is linear and injective.

On an interval of length $\ell$ orient the coordinate $s$ from a Dirichlet
endpoint when present. For $j=0,1,\ldots$ use the normalized modes

$$
\begin{aligned}
DD&\quad \sqrt{2/\ell}\sin((j+1)\pi s/\ell),\\
DN&\quad \sqrt{2/\ell}\sin((j+1/2)\pi s/\ell),\\
NN&\quad \ell^{-1/2}\quad(j=0),\qquad
\sqrt{2/\ell}\cos(j\pi s/\ell)\quad(j\ge1).
\end{aligned}
$$

Odd reflection at a Dirichlet endpoint and even reflection at a Neumann
endpoint give the ordinary Fourier completeness argument, with period
$4\ell$ in the mixed case. Tensor products give an orthonormal basis $B_j$
of $E$, now indexed by pairs of nonnegative integers. Each smooth
representative $b_j\in H$ satisfies $-\Delta b_j=\pi^2\omega_j b_j$ with
$\omega_j\ge0$. Green's formula for $v\in H$ gives

$$
\langle v,b_j\rangle_H=(1+\omega_j)\langle\iota v,B_j\rangle_E .
$$

The zero trace of $v$ removes the boundary term on Dirichlet sides and the normal
derivative of $b_j$ vanishes on the others. Thus every $v\in H$ supplies
`FormExpansion` for $f=\iota v$ and energy $q_R(v)/\pi^2$.
[Form.lean](../SquareFrame/Form.lean) proves that $b_j/\sqrt{1+\omega_j}$
form a Hilbert basis of $H$ by the weak identity and injectivity. Subtracting
the two Parseval identities yields the convergent energy expansion

$$
\sum_j\omega_j|\langle f,B_j\rangle_E|^2
=\|v\|_H^2-\|f\|_E^2=q_R(v)/\pi^2.
$$

## `WeakOuter` on the unit square

Use Dirichlet conditions on all four sides of $Q$. The basis is

$$
\phi_{mn}(p)=2\sin(m\pi(p_1+1/2))\sin(n\pi(p_2+1/2)).
$$

Index $(i,j)$ means $(m,n)=(i+1,j+1)$, with `squareFreq` equal to $m^2+n^2$.
For `HoleModes y` retain all pairs with $m^2+n^2\le y^2$. Take
$g_h(p)=\sum h_{mn}\phi_{mn}((p-\delta)/r)$ in $H^1_0(K^\circ)$.
Let $J(t,h)$ be the sum of the zero extensions of $f_t$ and $g_h$ to $Q$.
Approximation by compactly supported smooth functions shows these extensions
belong to $H^1_0(Q)$ and their weak gradients extend by zero. The two
supports overlap only on a null set. The change of variables contributes
$r^2$ to squared mass and cancels the gradient factor $r^{-2}$ in energy.
Thus the linear map $J$ satisfies

$$
\|J(t,h)\|_2^2=M(t)+(y/x)^2 M(h),\qquad
q_Q(J(t,h))/\pi^2=A(t)+\sum (m^2+n^2)h_{mn}^2 .
$$

For **every** $0<\rho\le r$, equivalently $0<\rho$ and $x^2\rho^2\le y^2$,
take `mask` to be multiplication on $L^2(Q)$ by the indicator of
$K_\rho=\delta+[-\rho/2,\rho/2]^2$. This orthogonal projection $P$ satisfies
$\langle w,Pw\rangle=\|Pw\|^2$ and $\langle J(t,0),Pw\rangle=0$ since
$K_\rho\subseteq K$. The indices $(1,3)$ and $(3,1)$ select $\phi_{24}$
and $\phi_{42}$. These two modes acquire the same
minus sign when the coordinate shifts are removed. Squaring and applying
Fubini gives exactly `sfMass ρ δ₁ δ₂ a b` in
[Exception.lean](../SquareFrame/Exception.lean) for
$\|P(a\phi_{24}+b\phi_{42})\|^2$. No Sobolev regularity of $Pw$ is needed.

## `WeakCut` on the dilated frame

Extend the sides of $xK$ across $xQ$. Put $a=(x-y)/2$ and let
$(u,v)=(a-x|\delta_1|,a+x|\delta_1|)$ and
$(w,z)=(a-x|\delta_2|,a+x|\delta_2|)$. Label the four corners by
$(u,w),(u,z),(v,w),(v,z)$ and then the four strips by thickness $u,v,w,z$
and length $y$. This is the order of `pieceFreq` in
[Fourier.lean](../SquareFrame/Fourier.lean), retaining distinct pieces even
when widths coincide.

For each open piece $R_l$ take $T_l t$ to be the restriction of
$p\mapsto f_t(p/x)$ and put $Q_l(t)=q_{R_l}(T_l t)/\pi^2$. Restricting
smooth compactly supported approximants and passing to traces gives zero
trace on each inherited side. Leave the cuts free. The rectangle bases
therefore use $DN$ in both corner directions and $DD$ across each strip
with $NN$ along its length. The squared frequencies in units of $\pi^2$ are

$$
\left(\frac{i+1/2}{d}\right)^2+\left(\frac{j+1/2}{d'}\right)^2
\quad\text{and}\quad
\left(\frac{i+1}{d}\right)^2+\left(\frac{j}{y}\right)^2
$$

for corner dimensions $d,d'$ and strip thickness $d$, respectively. The
restricted functions need no Neumann condition. The cuts have measure zero,
so dilation in two dimensions gives
$\sum_l\|T_l t\|_2^2=x^2M(t)$ and $\sum_l Q_l(t)=A(t)$.
The rectangle argument supplies `FormExpansion` on each piece.

## Why the data suffice

Together these constructions give `WeakData` for the same $\mu$ at each
trial level. [Fourier.lean](../SquareFrame/Fourier.lean) and
[Trial.lean](../SquareFrame/Trial.lean) derive the finite comparisons.
The low coordinates include every mode at equality. If they vanish for a
nonzero function, Parseval forces a nonzero coefficient strictly above the
threshold, making the excess energy positive. The eigenfunction construction
supplies `HasWeakData` for every $k$, including repeated eigenvalues.
Applying `strict_polya_area` in [Dirichlet.lean](../SquareFrame/Dirichlet.lean)
gives $\lambda_k>4\pi k/|\Omega|$.

Alternatively let $S$ contain exactly the maximum Rayleigh quotients of all
$k$-dimensional form subspaces. Disjoint smooth bumps show $S$ is nonempty.
The construction above gives the `realize` hypothesis of `strict_polya_minmax`.
For strictness at the infimum put $x_0=\sqrt{4\pi k/|\Omega|}/\pi$.
When the exceptional estimate applies at $x_0$,
[Margin.lean](../SquareFrame/Margin.lean) fixes its **side length** $\rho$.
For a zero extension $f$ orthogonal to the eleven modes below weight 20,
let $w$ be its projection onto weight 20. The mass bound
$\|Pw\|^2\ge\alpha\|w\|^2$ and $\langle f,w-Pw\rangle=\|w\|^2$ imply
$\|w\|^2\le(1-\alpha)\|f\|^2$ by Cauchy–Schwarz. The next weight is 25,
so $q_Q(f)/\pi^2\ge(20+5\alpha)\|f\|^2$. Since $x_0^2<20+5\alpha$,
the eleven coordinates remain injective on nearby low-energy trial spaces,
even if the area cutoff ceases to hold.
[Variational.lean](../SquareFrame/Variational.lean) controls the other
counts on a common right neighborhood by first bounding the number of rows
and then controlling their finitely many floors. This gives a uniform
positive gap above $4\pi k/|\Omega|$ for every element of $S$.
The min–max principle identifies $\inf S=\lambda_k$.
