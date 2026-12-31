# Matrices of smooth functions with prescribed Taylor series at endpoints

By Borel's lemma, the Taylor series of a smooth function on an interval $[a,b]$ at $a$ and at $b$ can be
prescribed arbitrarily. This library proves the corresponding statements for matrices.

- Every invertible matrix of formal power series at the endpoints comes from an invertible matrix of smooth
  functions.
- An idempotent matrix of formal power series at the endpoints comes from an idempotent matrix of smooth
  functions if and only if it has the same rank at both endpoints.
- For idempotent matrices of smooth functions, every isomorphism between their Taylor series comes from an
  isomorphism between the matrices.

The results are stated for families of intervals, together with their consequences for $K_0$ and $K_1$.

## Results

For a family of intervals $[a_i,b_i]$ with $a_i\lt b_i$, let $R$ be the product of the rings
$C^\infty_{\mathrm{ext}}([a_i,b_i];\mathbb{C})$ of the complex functions on $[a_i,b_i]$ which extend to smooth
functions on open neighbourhoods. Let $Q$ be the product of the rings
$\mathbb{C}[[y_i^-]]\times\mathbb{C}[[y_i^+]]$ of formal power series at the two endpoints. The Taylor map
$R\to Q$ sends a family of functions to their Taylor series. The declarations below are in the
`EndpointMatrices` namespace.

| Result | Lean declaration |
| --- | --- |
| The Taylor map is surjective. | [`endpointTaylor_surjective`](Lifting.lean#L242) |
| For finitely many disjoint intervals, the elements of $R$ are the restrictions of smooth functions on the line. | [`SmoothRing.exists_contDiff_eqOn`](Lifting.lean#L199) |
| An idempotent matrix over $C^\infty_{\mathrm{ext}}([a,b];\mathbb{C})$ or over $\mathbb{C}[[y]]$ is conjugate to $\mathrm{diag}(1,\dots,1,0,\dots,0)$. | [`exists_eq_conj_diagIdem`](Idempotent.lean#L229), [`exists_eq_conj_diagIdem_powerSeries`](Idempotent.lean#L245) |
| For an idempotent matrix $P$ over $C^\infty_{\mathrm{ext}}([a,b];\mathbb{C})$ and a point $x_0$ of $[a,b]$, the equation $G'=[P',P]G$ with $G(x_0)=1$ has an invertible solution over the same ring, and $G^{-1}PG$ is the constant matrix $P(x_0)$. | [`exists_parallelTransport`](ParallelTransport.lean#L279) |
| For $m$ intervals, the ranks give isomorphisms $K_0(R)\cong\mathbb{Z}^m$ and $K_0(Q)\cong\mathbb{Z}^{2m}$. The map $K_0(R)\to K_0(Q)$ repeats the rank on each interval at its two endpoints. | [`kZero_smoothRing_bijective`](KTheory.lean#L206), [`kZero_endpointRing_bijective`](KTheory.lean#L215), [`rankHom_map_endpointTaylor`](KTheory.lean#L236) |
| The map $\mathrm{GL}_n(R)\to\mathrm{GL}_n(Q)$ is surjective. The second theorem says the same for a matrix together with its inverse. | [`generalLinearGroup_map_endpointTaylor_surjective`](Lifting.lean#L249), [`exists_lift_with_inverse`](Lifting.lean#L259) |
| An idempotent matrix over $Q$ lifts to an idempotent matrix over $R$ of the same size if and only if its ranks at the two endpoints of each interval agree. | [`exists_isIdempotentElem_lift_iff`](Lifting.lean#L270) |
| Let $p$ and $q$ be idempotent matrices over $R$. Every isomorphism between their images over $Q$ lifts to an isomorphism between $p$ and $q$. | [`exists_rectangular_lift`](Lifting.lean#L286) |
| Isomorphic idempotent matrices over $R$ have the same rank at every point of every interval. | [`rank_eval_eq_of_mul_eq`](Lifting.lean#L312) |
| The Taylor map is surjective on $K_1$. | [`kOne_map_endpointTaylor_surjective`](KOne.lean#L125) |
| Let $I$ be the kernel of the Taylor map, and let $\mathbb{C}\oplus I$ be $I$ with an adjoined unit. The kernel of $K_0(\mathbb{C}\oplus I)\to K_0(\mathbb{C})$ is zero. | [`scalarRelKZero_flatIdeal`](FlatIdeal.lean#L164) |

The family of intervals may be infinite, except for the two isomorphisms for $K_0$ and for
`SmoothRing.exists_contDiff_eqOn`. Only the last one assumes that the intervals are disjoint.

[EndpointMatrices.lean](../EndpointMatrices.lean) lists these theorems with their numbers in the manuscript from
which they are taken (see the [overview](../README.md#source-of-the-statements)).

## Definitions

- $R$, $Q$ and the Taylor map are `SmoothRing a b`, `EndpointRing ι` and `endpointTaylor`
  ([Lifting](Lifting.lean)). The two ranks of an idempotent matrix over $Q$ on an interval are the ranks of its
  constant terms at the two endpoints. An isomorphism from $p$ to $q$ is a pair of matrices $u$ and $v$ with
  $u=qup$, $v=pvq$, $vu=p$ and $uv=q$.
- `smoothExt a b` ([SmoothInterval](SmoothInterval.lean)) is the ring
  $C^\infty_{\mathrm{ext}}([a,b];\mathbb{C})$. A smooth extension to the whole line can always be chosen
  (`smoothExt.exists_contDiff_eqOn`).
- `taylor` ([Taylor](Taylor.lean)) has the coefficients $f^{(k)}(x)/k!$, with one-sided derivatives at the
  endpoints. The coefficient of index $k$ can be computed with every extension of $f$ which is $k$ times
  continuously differentiable near $x$ (`coeff_taylor`). The variable of the power series is $t-x$, also at the
  right endpoint.
- $K_0$ is `KZero` of the library [BanachK](../BanachK/README.md#definitions). For a ring homomorphism
  $f:A\to\mathbb{C}$, `rankHom f` ([KTheory](KTheory.lean)) sends the class of an idempotent matrix $p$ over $A$ to
  the rank of $f(p)$.
- `KOne A` ([KOne](KOne.lean)) is the abelianization of the union of the groups $\mathrm{GL}_n(A)$, where $g$ is
  identified with $\mathrm{diag}(g,1)$.
- $I$ is `flatIdeal` ([FlatIdeal](FlatIdeal.lean)). A family of functions belongs to it if and only if all
  functions vanish with all their derivatives at both endpoints (`mem_flatIdeal_iff`). For a complex algebra $D$
  which need not have a unit, `scalarRelKZero D` is the kernel of $K_0(\mathbb{C}\oplus D)\to K_0(\mathbb{C})$.

## The argument

1. **Taylor series.** [Borel](Borel.lean) proves Borel's lemma: every sequence of complex numbers, or of vectors
   of a real Banach space, is the sequence of derivatives of a smooth function at a given point. With a cutoff
   the derivatives can be prescribed at two points.
2. **Paths.** For invertible complex matrices $A$ and $B$, the polynomial $\det(A+z(B-A))$ does not vanish at
   $z=0$ and $z=1$. A smooth curve from $0$ to $1$ in the complex plane which avoids its finitely many zeros gives
   a smooth path of invertible matrices from $A$ to $B$ ([Path](Path.lean)).
3. **Invertible matrices.** Let $F$ be a smooth matrix with the given Taylor series at both endpoints, and let
   $\Gamma$ be a smooth path of invertible matrices from $F(a)$ to $F(b)$. For $x$ near an endpoint all matrices
   $\Gamma(x)+s(F(x)-\Gamma(x))$ with $0\le s\le 1$ are invertible, by compactness. Take a cutoff $\chi$ with
   values in $[0,1]$ which is $1$ near the endpoints and vanishes outside this neighbourhood. Then
   $\Gamma+\chi(F-\Gamma)$ is invertible everywhere and has the same Taylor series as $F$
   ([Invertible](Invertible.lean)).
4. **Idempotent matrices.** Two idempotents $p$ and $q$ are conjugate if $pq+(1-p)(1-q)$ is invertible. Hence for
   an idempotent matrix $P$ over the ring of $[a,b]$ the conjugacy class of the matrix $x\mapsto P(a+t(x-a))$ does
   not change locally in $t\in[0,1]$, and $P$ is conjugate to the constant matrix $P(a)$. An idempotent matrix of
   power series is conjugate to its constant term for the same reason ([Idempotent](Idempotent.lean)). The
   differential equation in the table gives another proof of the first statement
   ([ParallelTransport](ParallelTransport.lean)). The other files do not need it.
5. **Lifting.** By 4, an idempotent matrix over $Q$ is conjugate to a diagonal one at each endpoint. If the two
   ranks agree, the diagonal matrices are the same, and 3 lifts the two conjugating matrices. An isomorphism
   between idempotent matrices of rank $d$ corresponds to an invertible matrix of size $d$, which lifts by 3
   ([Lifting](Lifting.lean)). The lifts are constructed for one interval first. A matrix over a product of rings
   is a family of matrices over the factors.
6. **The groups $K_0$ and $K_1$.** The ranks determine the class of an idempotent matrix by 4. For finitely many
   intervals every family of integers $d_j$ occurs: take an integer $k\ge 0$ with $d_j+k\ge 0$ for all $j$, realize
   the numbers $d_j+k$ as the ranks of a diagonal idempotent matrix, and subtract the class of the identity matrix
   of size $k$. This gives $K_0$ of the two rings. Every class in $K_1(Q)$ is the class of an invertible matrix of
   finite size, which lifts by 3.
7. **The flat ideal.** An idempotent matrix over $\mathbb{C}\oplus I$ is a pair of a complex idempotent matrix $A$
   and an idempotent matrix $P$ over $R$ with the constant Taylor series $A$. By 5 the identity of the image of $A$
   over $Q$ lifts to an isomorphism between $A$ and $P$ over $R$. Its Taylor series are constant with the value $A$
   at every endpoint, so it is defined over $\mathbb{C}\oplus I$. Hence every class in $K_0(\mathbb{C}\oplus I)$
   comes from $K_0(\mathbb{C})$ ([FlatIdeal](FlatIdeal.lean)).

## Scope

Two classical facts connect these statements with algebraic K-theory spectra. They are not proved here:

- for a unital ring $A$, the groups $K_0(A)$ and $K_1(A)$ are naturally isomorphic to $\pi_0$ and $\pi_1$ of the
  nonconnective $K$-theory spectrum of $A$;
- for a complex algebra $D$, the kernel of $K_0(\mathbb{C}\oplus D)\to K_0(\mathbb{C})$ is $\pi_0$ of the homotopy
  fibre of $K(\mathbb{C}\oplus D)\to K(\mathbb{C})$, because the map $\mathbb{C}\oplus D\to\mathbb{C}$ has a section.

The library [HUnital](../HUnital/README.md) proves that the ideal $I$ is H-unital.
