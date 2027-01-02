# Taylor series of smooth kernels

Borel's lemma says that every formal power series with complex coefficients is the Taylor series at $0$ of a smooth
complex function on the line. This library proves a version with parameters and common support, and applies it to
algebras of smooth kernels. The functions and kernels on this page are complex, except for coordinates and cutoff
functions, which are real.

Let $S^1$ be a circle. The library [SmoothKernels](../SmoothKernels/README.md) defines three algebras without unit:

- $\mathcal B=C_c^\infty(\mathbb{R}\times\mathbb{R})$, the smooth kernels with compact support on the line, with the
  product $(KL)(u,v)=\int K(u,w)L(w,v)dw$,
- $\mathcal D=C_c^\infty(S^1\times\mathbb{R}\times\mathbb{R})$, the smooth families $K(x,u,v)$ of kernels with a
  common bound for the supports, with this product for every $x\in S^1$,
- $\mathcal T$, the formal power series whose coefficients are kernels in $\mathcal B$ which vanish outside a common
  square, with the product of power series.

A function is flat at a point if it vanishes there with all its derivatives. For a given set $Y$ of $m$ points of
the circle let $\mathcal J$ be the ideal of the families in $\mathcal D$ which are flat at all points $(x,u,v)$ with
$x\in Y$, and let $\mathcal A=\mathcal D/\mathcal J$. The library proves that the Taylor series at the points of $Y$
identify $\mathcal A$ with $\mathcal T^m$, and that the evaluation $\mathcal A\to\mathcal B^m$ at these points
induces an isomorphism of the groups $K_0$ relative to the scalars.

## Results

The declarations below are in the `KernelJets` namespace. The circle is $S^1=\mathbb{R}/\mathbb{Z}T$ with $T\gt 0$.

| Smooth functions | Lean declaration |
| --- | --- |
| Borel's lemma with parameters and common support. Let $K$ be a compact subset of a real normed space $P$, let $a_0,a_1,\dots$ be smooth functions on $P$ with support in $K$, and let $U$ be a neighbourhood of $0$ in $\mathbb{R}$. There is a smooth function $F(y,z)$ on $\mathbb{R}\times P$ with compact support in $U\times K$ such that $\partial_y^jF(0,z)/j!=a_j(z)$ for all $j$ and $z$. | [`exists_contDiff_taylor_eq`](Borel.lean#L131) |
| The Taylor series at a point of $S^1$, in a given coordinate, define a surjective homomorphism $C^\infty(S^1)\to\mathbb{C}[[y]]$. Its kernel is the ideal of the functions which are flat at this point. | [`scalarTaylor_surjective`](Scalars.lean#L134), [`scalarTaylor_eq_zero_iff`](Scalars.lean#L94) |
| The Taylor series at $m$ different points of $S^1$, in given coordinates, define a surjective homomorphism $C^\infty(S^1)\to\mathbb{C}[[y]]^m$. Its kernel is the ideal of the functions which are flat at all these points. | [`scalarTaylor_pi_surjective`](Scalars.lean#L120), [`scalarTaylor_pi_eq_zero_iff`](Scalars.lean#L111) |
| Let $a\lt b$. For the functions on $[a,b]$ which extend to smooth functions on a neighbourhood of $[a,b]$, the Taylor series at $a$ and $b$ define a surjective homomorphism to $\mathbb{C}[[y]]\times\mathbb{C}[[y]]$. Every such function has an extension to a smooth function $g$ on the line. The given function belongs to the kernel if and only if $g^{(j)}(a)=g^{(j)}(b)=0$ for all $j$. This does not depend on the choice of $g$. | [`taylorPair_surjective_and_eq_zero_iff`](Scalars.lean#L147), [`EndpointMatrices.smoothExt.exists_contDiff_eqOn`](../EndpointMatrices/SmoothInterval.lean#L65) |

For a complex algebra $D$, possibly without unit, let $\mathbb{C}\oplus D$ be the algebra which is obtained from $D$
by adding a unit, with the product $(c,x)(d,y)=(cd,cy+dx+xy)$. The group $K_{\mathbb{C},0}(D)$ is the kernel of the
map $K_0(\mathbb{C}\oplus D)\to K_0(\mathbb{C})$ of algebraic K-groups which is induced by $(c,x)\mapsto c$.

| Smooth kernels | Lean declaration |
| --- | --- |
| The Taylor series at the points of $Y$, in given coordinates, define an isomorphism of algebras $\mathcal A\cong\mathcal T^m$. | [`quotientJets_bijective`](JetQuotient.lean#L121) |
| The evaluation $\mathcal A\to\mathcal B^m$ at the points of $Y$ has a section which is a homomorphism of algebras. | [`exists_section`](JetQuotient.lean#L131) |
| The evaluation induces an isomorphism $K_{\mathbb{C},0}(\mathcal A)\cong K_{\mathbb{C},0}(\mathcal B^m)$. | [`scalarRelMap_evalZero_bijective`](JetKZero.lean#L193) |

[KernelJets.lean](../KernelJets.lean) gives the numbers of these statements in the manuscript from which they are
taken (see the [overview](../README.md#source-of-the-statements)).

## Definitions

- Let $\Gamma$ be a subgroup of $\mathbb{R}$ and $p$ a point of $\mathbb{R}/\Gamma$. `LocalParam Γ p`
  ([Coordinates](Coordinates.lean)) consists of the smooth functions $\psi:\mathbb{R}\to\mathbb{R}$ for which
  $\psi(0)$ represents $p$ and $\psi'(0)\ne 0$. On a circle the inverse function of $\psi$ near $\psi(0)$ is a
  coordinate at $p$ with the value $0$ at $p$. Regard a smooth function $f$ on $\mathbb{R}/\Gamma$ as a
  $\Gamma$-periodic function on the line. Its Taylor coefficient of index $j$ in this coordinate is the $j$-th
  derivative of $f(\psi(y))$ at $y=0$, divided by $j!$.
- Every coordinate with the value $0$ at $p$ is of this form. Let $c$ be a real function which is smooth near a
  number $b$ that represents $p$, with $c(b)=0$ and $c'(b)\ne 0$. There is a $\psi$ which is inverse to $c$ near $b$
  and $0$ (`LocalParam.exists_of_coordinate`), and the Taylor series defined with $\psi$ is the Taylor series in the
  coordinate $c$ (`LocalParam.iteratedDeriv_comp_eq`).
- `smoothFunctions Γ` ([Scalars](Scalars.lean)) is the algebra of the functions on $\mathbb{R}/\Gamma$ which are
  smooth as $\Gamma$-periodic functions on the line, and `scalarTaylor ψ` is the homomorphism from it to
  $\mathbb{C}[[y]]$ which is given by the Taylor series. In Lean the variable of the power series is `X`.
- Let `p` be a family of points `p i`, and let `ψ` be a family of coordinates `ψ i` at these points. `jetKernels p`
  ([JetQuotient](JetQuotient.lean)) is the algebra $\mathcal A$ for the set $Y$ of the points `p i`. The
  homomorphism `quotientJets ψ` is given by the Taylor series at these points, and `evalZero p` is the evaluation.
  The values of `evalZero` are the constant coefficients of the Taylor series (`quotientJets_apply_zero`). In the
  results the family is finite and the points are different.
- `scalarRelKZero D` is the group $K_{\mathbb{C},0}(D)$. It is defined in the library
  [EndpointMatrices](../EndpointMatrices/README.md) with the group $K_0$ of
  [BanachK](../BanachK/README.md#definitions). A homomorphism `f` of algebras induces the homomorphism
  `scalarRelMap f` ([ScalarRelative](ScalarRelative.lean)).

## The argument

1. **Borel's lemma.** The function $F$ is the sum of a series with the terms $g_j(y)a_j(z)$, multiplied by a cutoff
   function of $y$. Here $g_j$ is a smooth function with compact support and with the Taylor series $y^j$ at $0$.
   The functions $g_j$ are chosen so that the series converges with all its derivatives ([Borel](Borel.lean)).
2. **Points of the circle.** Let $b$ be a number which represents the point $p$. Let $s(x)=\sin(2\pi(x-b)/T)$ and
   $c(x)=\cos(2\pi(x-b)/T)$. There are smooth functions $h$ and $\chi$ on the line such that the coordinate is equal
   to $h(s(x))$ near $p$, and such that $\chi(c(x))$ is $1$ near $p$ and $0$ near the other points of $Y$. Let
   $F(y,z)$ be the function of 1 for the given Taylor series at $p$. Then $\chi(c(x))F(h(s(x)),z)$ is a smooth
   function of $x$ and $z$ with the period $T$ in $x$. The sum of these functions over the points of $Y$ has the
   given Taylor series at all these points ([TaylorCircle](TaylorCircle.lean)).
3. **Flatness.** Let $F(x,z)$ be a smooth function with the period $T$ in $x$, and let all Taylor coefficients of
   $G(y,z)=F(\psi(y),z)$ at $y=0$ be zero as functions of $z$. Partial derivatives commute, so all partial
   derivatives of $G$ vanish at the points $(0,z)$. Because $\psi$ has a smooth inverse near $0$ and $F$ is
   periodic, $F$ is flat at the points $(x,z)$ for which $x$ represents $p$ ([TaylorFlat](TaylorFlat.lean)). So the
   Taylor series of an element of $\mathcal D$ at the points of $Y$ are zero if and only if it belongs to
   $\mathcal J$.
4. **Products.** By differentiation under the integral sign and the Leibniz rule the Taylor series define a
   homomorphism $\mathcal D\to\mathcal T^m$ ([Jets](Jets.lean)). The coefficients of $m$ given series in
   $\mathcal T$ vanish outside a common square. So by 2, with the parameters $z=(u,v)$, the homomorphism is
   surjective, and $\mathcal A\cong\mathcal T^m$. The section of the evaluation sends $(K_1,\dots,K_m)$ to the class
   with the constant Taylor series $K_1,\dots,K_m$ ([JetQuotient](JetQuotient.lean)). Without parameters one obtains
   the statements on $C^\infty(S^1)$ ([Scalars](Scalars.lean)). The statement on the interval is taken from the
   libraries `EndpointMatrices` and `HUnital`.
5. **Inverses.** Let $x$ be a square matrix over the kernel of the evaluation. At every point of $Y$ its Taylor
   series is a power series $\sum_{n\ge 1}x_ny^n$ whose coefficients are matrices of kernels which vanish outside a
   common square. Let $z_0=0$ and $z_n=-x_n-\sum_{i\lt n}x_{n-i}z_i$. The matrices $z_n$ vanish outside the same
   square, so they define a matrix $z$ over the kernel of the evaluation with $x+z+xz=0$. Over
   $\mathbb{C}\oplus\mathcal A$ this says that $(1+x)(1+z)=1$. For the same reason $1+z$ has a right inverse. So
   $1+x$ is invertible ([JetKZero](JetKZero.lean)).
6. **Idempotents.** The evaluation and its section induce homomorphisms
   $\mathbb{C}\oplus\mathcal A\to\mathbb{C}\oplus\mathcal B^m\to\mathbb{C}\oplus\mathcal A$ which are the identity
   on $\mathbb{C}$. Let $P$ be an idempotent matrix over $\mathbb{C}\oplus\mathcal A$, and let $Q$ be its image
   under their composition. The matrices $P$ and $Q$ have the same image over $\mathbb{C}\oplus\mathcal B^m$, so
   $Q-P$ is a matrix over the kernel of the evaluation. By 5 the matrix $QP+(1-Q)(1-P)=1+(Q-P)(2P-1)$ is invertible,
   and it conjugates $P$ to $Q$. So $P$ and $Q$ have the same class in $K_0$. This gives the isomorphism of the
   groups $K_{\mathbb{C},0}$ ([ScalarRelative](ScalarRelative.lean), [JetKZero](JetKZero.lean)).

## Scope

The groups $K_{\mathbb{C},0}(\mathcal B)$ and $K_{\mathbb{C},0}(\mathcal B^m)$ are computed in the library
[KernelKZero](../KernelKZero/README.md). The negative K-groups of these algebras are not formalized. Smooth functions
on a circle are defined as smooth periodic functions on the line, and the library does not compare them with the
smooth functions on the circle as a manifold in Mathlib.
