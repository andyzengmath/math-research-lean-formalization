# Algebras of smooth kernels

The smooth functions $K(u,v)$ with compact support on $\mathbb{R}\times\mathbb{R}$ are the smooth kernels with
compact support on the line. They form an algebra without unit, with the product

$$
(KL)(u,v)=\int K(u,w)L(w,v)dw.
$$

This library proves that the following algebras are H-unital over $\mathbb{Q}$: this algebra, the algebra of the
smooth families of kernels over a circle with a common bound for the supports, the ideal of the families which are
flat over a given closed subset of the circle, the quotient by this ideal, and the algebra of formal power series of
kernels with a common bound for the supports. A function is flat at a point if it vanishes there with all its
derivatives. The functions and kernels on this page are complex. The page of the library
[HUnital](../HUnital/README.md) explains H-unital algebras and how they are related to excision in algebraic
K-theory.

## Results

The declarations below are in the `SmoothKernels` namespace, except for `IsHUnital.of_retract`, which is in the
`HUnital` namespace. In the first table $C$ is a closed subset of a circle $S^1$.

| H-unital algebra | Lean declaration |
| --- | --- |
| $\mathcal B=C_c^\infty(\mathbb{R}\times\mathbb{R})$, with the product above | [`isHUnital_lineKernels`](LineKernels.lean#L199) |
| $\mathcal D=C_c^\infty(S^1\times\mathbb{R}\times\mathbb{R})$, the smooth families $K(x,u,v)$ of such kernels, with the product above for every $x\in S^1$ | [`isHUnital_kernelFamilies`](FlatKernels.lean#L200) |
| The ideal $\mathcal J$ of the families in $\mathcal D$ which are flat at all points $(x,u,v)$ with $x\in C$ | [`isHUnital_flatKernels`](FlatKernels.lean#L121) |
| The quotient $\mathcal D/\mathcal J$ | [`isHUnital_kernelFamilies_quotient`](FlatKernels.lean#L218) |
| $\mathcal T$, the formal power series $\sum_{j\ge 0}K_jy^j$ whose coefficients are kernels in $\mathcal B$ which vanish outside a common square, with the product of power series | [`isHUnital_formalKernels`](FormalKernels.lean#L137) |

The algebras are H-unital over every subfield of $\mathbb{C}$, in particular over $\mathbb{Q}$. The results on
$\mathcal D$, $\mathcal J$ and $\mathcal D/\mathcal J$ hold for families over the quotient $B/\Gamma$ of a real
normed space $B$ of finite dimension by a subgroup $\Gamma$, see [Definitions](#definitions). For the circle they
are stated together in [`isHUnital_addCircle`](FlatKernels.lean#L225).

The ideals of an algebra in the next table are linear subspaces.

| Tools | Lean declaration |
| --- | --- |
| Let $F_i(u,p)$ be finitely or countably many smooth functions on $\mathbb{R}\times P$ which vanish for $\lvert u\rvert\gt a$, where $P$ is a real normed space of finite dimension. There are a smooth function $h(u,w)$ with compact support and, for every $i$, a smooth function $Y_i(u,p)$ which vanishes for $\lvert u\rvert\gt a$, such that $F_i(u,p)=\int h(u,w)Y_i(w,p)dw$. Moreover, a continuous function $g$ which vanishes for $\lvert w\rvert\gt a$ is zero if $\int h(u,w)g(w)dw=0$ for all $u$. | [`exists_kernel_division`](Division.lean#L152), [`evenOp_eq_zero`](InfiniteOrder.lean#L74) |
| Let $K_i$ be finitely or countably many kernels in $\mathcal B$ which vanish outside the square $[-a,a]\times[-a,a]$. There are a kernel $h$ in $\mathcal B$ and, for every $i$, a kernel $Y_i$ in $\mathcal B$ which vanishes outside the same square, such that $K_i=hY_i$. Moreover, a kernel $Z(u,v)$ which vanishes for $\lvert u\rvert\gt a$ is zero if $hZ=0$. | [`lineKernels.exists_left_division`](LineKernels.lean#L175) |
| An algebra $D$ over a field is H-unital if for every finite subset there are an element $h$ of $D$ and a right ideal $W$ such that $y\mapsto hy$ is injective on $W$ and the finite subset lies in $hW$. | [`isHUnital_of_leftFactor_ideal`](Criterion.lean#L39) |
| Let $A\to D\to A$ be homomorphisms of algebras whose composition is the identity. If $D$ is H-unital, then so is $A$. | [`IsHUnital.of_retract`](Criterion.lean#L79) |
| Let $S$ be a two-sided ideal of a complex algebra $D$. If $S$ and $D$ are H-unital over a subfield of $\mathbb{C}$, then so is $D/S$. | [`isHUnital_quotient`](Criterion.lean#L154) |

[SmoothKernels.lean](../SmoothKernels.lean) gives the number of the theorem in the manuscript from which the
statements on the five algebras are taken (see the [overview](../README.md#source-of-the-statements)).

## Definitions

- `lineKernels` ([LineKernels](LineKernels.lean)) is the algebra $\mathcal B$ of smooth complex functions with
  compact support on the plane. In the manuscript the kernels are half-densities, which Lebesgue measure identifies
  with functions.
- `kernelFamilies Γ` ([KernelFamilies](KernelFamilies.lean)) is the algebra $\mathcal D$ for a real normed space $B$
  and a subgroup $\Gamma$. It consists of the functions $K(x,u,v)$ on $(B/\Gamma)\times\mathbb{R}\times\mathbb{R}$
  which are smooth as $\Gamma$-periodic functions on $B\times\mathbb{R}\times\mathbb{R}$ and vanish for
  $\lvert u\rvert\gt R$ and for $\lvert v\rvert\gt R$, for some $R$. If $B/\Gamma$ is compact, the second condition
  means compact support (`mem_kernelFamilies_iff_hasCompactSupport`). For $B=\mathbb{R}$ and $\Gamma=\mathbb{Z}T$
  with $T\gt 0$ this is the algebra for the circle $S^1=\mathbb{R}/\mathbb{Z}T$ (`mem_kernelFamilies_addCircle`).
- `flatKernels Γ C` ([FlatKernels](FlatKernels.lean)) is the ideal $\mathcal J$ for a subset $C$ of $B/\Gamma$,
  where $B$ has finite dimension. All derivatives in the variables $x$, $u$ and $v$ vanish at the points with
  $x\in C$. This is the condition `IsFlatOn` of the library `HUnital` for the periodic function.
- `formalKernels` ([FormalKernels](FormalKernels.lean)) is the algebra $\mathcal T$. Its elements are the sequences
  $K_0,K_1,\dots$ of kernels for which there is a number $R$ such that all of them vanish outside
  $[-R,R]\times[-R,R]$. The product of two sequences $K$ and $L$ has the terms $\sum_{i+j=n}K_iL_j$.
- The quotient `D ⧸ S` by a two-sided ideal is the quotient of modules with the product $[a][b]=[ab]$ (`mk_mul_mk`,
  [Criterion](Criterion.lean)).

## The argument

1. **Criterion.** Let $h$ and $W$ be as in the third result of the second table. The right ideal $D_0=hW$ contains
   the finite subset, and $\Phi(hy)=h\otimes y$ for $y\in W$ defines a right $D$-linear map $D_0\to D\otimes D$. Its
   composition with the multiplication is the identity on $D_0$. So the criterion
   [`isHUnital_of_splitting`](../HUnital/Insertion.lean#L207) applies ([Criterion](Criterion.lean)).
2. **Operators of infinite order.** For positive numbers $c_0,c_1,\dots$ let $Q_cf=\sum_{k\ge 0}(-1)^kc_kf^{(2k)}$.
   This series need not converge for every smooth $f$. In Lean the operator is `evenOp`, with the value $0$ where
   the series does not converge absolutely. Let $F_i(u,p)$ be finitely or countably many smooth functions which
   vanish for $\lvert u\rvert\gt a$, with parameters $p$ in a space of finite dimension. The numbers
   $0\lt c_k\le 1/(2k)!$ can be chosen so small that the functions $Q_cF_i$, with the derivatives in the variable
   $u$, are smooth in $(u,p)$, and that for every $i$ and $p$ the term with the index $k$ is bounded by $2^{-k}$ for
   all large $k$, uniformly in $u$ ([InfiniteOrder](InfiniteOrder.lean)). J. Dixmier and P. Malliavin used such
   operators in *Factorisations de fonctions et de vecteurs indéfiniment différentiables*, Bull. Sci. Math. 102
   (1978), 305–330 ([Zbl 0392.43013](https://zbmath.org/3608570)).
3. **The symbol.** Let $s(\xi)=\sum_{k\ge 0}c_k(2\pi\xi)^{2k}$. This is a positive continuous function which grows
   faster than every polynomial, because $0\lt c_k\le 1/(2k)!$. Let $\hat f(\xi)=\int f(u)e^{-2\pi iu\xi}du$ be the
   Fourier transform. The Fourier transform $E$ of $1/s$, in Lean `fundamentalSolution`, is smooth
   (`contDiff_fundamentalSolution`). By the bound in 2 the Fourier transform of $Q_cf$ for $f(u)=F_i(u,p)$ is
   $s\hat f$ ([Symbol](Symbol.lean)).
4. **Division.** For these functions $f$, Fourier inversion gives $\int E(w-u)(Q_cf)(w)dw=f(u)$. If a continuous
   function $g$ vanishes for $\lvert w\rvert\gt a$, and $\int E(w-u)g(w)dw=0$ for $\lvert u\rvert\le a$, then
   $\int\lvert\hat g\rvert^2/s=0$ and therefore $g=0$. Let $\sigma$ be a smooth function with compact support which
   is $1$ for $\lvert u\rvert\le a$, and $h(u,w)=\sigma(u)E(w-u)\sigma(w)$. Then
   $F_i(u,p)=\int h(u,w)(Q_cF_i)(w,p)dw$, and a continuous function $g$ which vanishes for $\lvert w\rvert\gt a$ is
   zero if $\int h(u,w)g(w)dw=0$ for all $u$ ([Division](Division.lean)).
5. **Kernels on the line and power series.** Let $K_i$ be finitely many kernels which vanish outside
   $[-a,a]\times[-a,a]$. With the variable $v$ as the parameter, 4 gives $K_i=h\cdot Q_cK_i$, and the kernels
   $Q_cK_i$ vanish outside the same square. The multiplication by $h$ is injective on the kernels which vanish for
   $\lvert u\rvert\gt a$. These kernels form a right ideal, so $\mathcal B$ satisfies the criterion
   ([LineKernels](LineKernels.lean)). For $\mathcal T$ apply this to the countably many coefficients of finitely
   many series at once, with the constant power series $h$ ([FormalKernels](FormalKernels.lean)).
6. **Families.** Let $C$ be closed, and let $K_i$ be finitely many elements of $\mathcal J$ which vanish for
   $\lvert u\rvert\gt a$ and for $\lvert v\rvert\gt a$. By
   [`exists_flat_divisor_quotient`](../HUnital/FlatDivision.lean#L368) there is a smooth function $\rho$ on
   $B/\Gamma$, flat on $C$ and positive outside $C$, such that the quotients $\rho^{-2}K_i$, with the value zero on
   $C$, are smooth. Apply 4 to them, as periodic functions on $B\times\mathbb{R}\times\mathbb{R}$ with $x$ and $v$
   as parameters. Then $K_i=(\rho h)(\rho Y_i)$ with $Y_i=Q_c(\rho^{-2}K_i)$. The multiplication by $\rho h$ is
   injective on the elements of $\mathcal J$ which vanish for $\lvert u\rvert\gt a$: they are zero at the points
   with $x\in C$, and at the other points one can divide by $\rho(x)$ and use 4. The algebra $\mathcal D$ is the
   case of the empty set, and $\mathcal D/\mathcal J$ follows from
   [excision for the bar complex](../HUnital/README.md#the-argument) ([FlatKernels](FlatKernels.lean)).

## Scope

The library contains no algebraic K-theory. Neither the theorem of Suslin and Wodzicki on excision nor the K-groups
of these algebras are formalized. Smooth functions on a circle are defined as smooth periodic functions on the line,
and the library does not compare them with the smooth functions on the circle as a manifold in Mathlib.
