# K₀ of algebras of smooth kernels

The smooth kernels $K(u,v)$ with compact support on the line, and the smooth kernels on a circle, form algebras
without unit, with the product

$$
(KL)(u,v)=\int K(u,w)L(w,v)dw.
$$

This library computes their groups $K_0$ relative to the scalars. These groups are infinite cyclic, and the class of
the kernel $h(u)\overline{h(v)}$ is a generator for every smooth function $h$ with compact support and with
$\int\lvert h\rvert^2=1$. For a closed arc of a circle, the library also computes $K_0$ of the algebra of the smooth
functions on the arc and the relative group $K_0$ of the algebra of the smooth families over the arc of kernels on the
line with a common bound for their supports. It computes the same groups for the algebras of the Taylor series of such
functions and families at the two endpoints of the arc. Functions and kernels on this page are complex unless stated
otherwise.

## Results

The declarations below are in the `KernelKZero` namespace. The circle is $S^1=\mathbb{R}/\mathbb{Z}T$ with $T\gt 0$.
Integrals over the circle are taken with respect to Lebesgue measure over one period, so the circle has the measure $T$.

For a complex algebra $D$, possibly without unit, let $\mathbb{C}\oplus D$ be the algebra which is obtained from $D$
by adding a unit, with the product $(c,x)(d,y)=(cd,cy+dx+xy)$. The group $K_{\mathbb{C},0}(D)$ is the kernel of the
map $K_0(\mathbb{C}\oplus D)\to K_0(\mathbb{C})$ of algebraic K-groups which is induced by $(c,x)\mapsto c$. An
idempotent $e$ of $D$ has a class $[e]$ in this group.

Let $\mathcal B=C_c^\infty(\mathbb{R}\times\mathbb{R})$ be the algebra of the smooth kernels with compact support on
the line, and let $\mathcal S=C^\infty(S^1\times S^1)$ be the algebra of the smooth kernels on the circle. For a
function $h$ let $e_h(u,v)=h(u)\overline{h(v)}$.

| The line and the circle | Lean declaration |
| --- | --- |
| Let $h$ be a smooth function with compact support on the line and with $\int\lvert h\rvert^2=1$. Then $e_h$ is an idempotent of $\mathcal B$, and $n\mapsto n[e_h]$ is an isomorphism $\mathbb{Z}\cong K_{\mathbb{C},0}(\mathcal B)$. | [`zsmul_rankOneKernel_bijective`](LineKernelKZero.lean#L254) |
| Let $h$ be a smooth function on the circle with $\int\lvert h\rvert^2=1$. Then $e_h$ is an idempotent of $\mathcal S$, and $n\mapsto n[e_h]$ is an isomorphism $\mathbb{Z}\cong K_{\mathbb{C},0}(\mathcal S)$. | [`zsmul_circleRankOne_bijective`](CircleKernelKZero.lean#L182) |
| Every kernel $K$ in $\mathcal B$ defines a compact operator on $L^2(\mathbb{R})$. It sends $f$ to a function whose value at $u$ is $\int K(u,w)f(w)dw$ for almost all $u$. This defines an injective homomorphism from $\mathcal B$ to the algebra of the compact operators, which induces an isomorphism of the groups $K_{\mathbb{C},0}$. | [`lineOperator_ae`](OperatorInclusion.lean#L109), [`lineOperator_injective`](OperatorInclusion.lean#L113), [`scalarRelMap_lineOperator_bijective`](OperatorInclusion.lean#L150) |
| The same is true for $\mathcal S$ and $L^2(S^1)$. | [`circleOperator_ae`](OperatorInclusion.lean#L217), [`circleOperator_injective`](OperatorInclusion.lean#L221), [`scalarRelMap_circleOperator_bijective`](OperatorInclusion.lean#L247) |
| Let $h$ be a vector of norm $1$ in a complex Hilbert space $H$, and let $p$ be the orthogonal projection to $\mathbb{C}h$. Then $n\mapsto n[p]$ is an isomorphism from $\mathbb{Z}$ to the group $K_{\mathbb{C},0}$ of the algebra of the compact operators on $H$. | [`zsmul_operatorTensor_bijective`](CompactOperators.lean#L167) |

A function is flat at a point if it vanishes there with all its derivatives. For a subset $C$ of the circle let $I_C$
be the ideal of the functions in $C^\infty(S^1)$ which are flat at all points of $C$. Let
$\mathcal D=C_c^\infty(S^1\times\mathbb{R}\times\mathbb{R})$ be the algebra of the smooth families $K(x,u,v)$ of
kernels with a common bound for the supports, with the product above for every $x\in S^1$. Let $\mathcal J_C$ be the
ideal of the families in $\mathcal D$ which are flat at all points $(x,u,v)$ with $x\in C$.

In the next table $Z$ is a closed arc of the circle with two different endpoints, $Y$ is the set of its two endpoints,
and $X$ is the complement of the interior of $Z$. A smooth function is flat on $Z$ if and only if it vanishes on $Z$.
So $C^\infty(S^1)/I_Z$ is the algebra of the restrictions of smooth functions to $Z$, while the elements of
$C^\infty(S^1)/I_Y$ are given by the Taylor series at the two endpoints. The same is true for $\mathcal D/\mathcal J_Z$
and $\mathcal D/\mathcal J_Y$. The function $h$ on the line is smooth, has compact support and satisfies
$\int\lvert h\rvert^2=1$.

| Arcs and points of the circle | Lean declaration |
| --- | --- |
| $I_X\cap I_Z=0$ and $I_X+I_Z=I_Y$, and the sequence $0\to I_X\to C^\infty(S^1)/I_Z\to C^\infty(S^1)/I_Y\to 0$ is exact. | [`closedCover_functions`](FlatCover.lean#L281) |
| $\mathcal J_X\cap\mathcal J_Z=0$ and $\mathcal J_X+\mathcal J_Z=\mathcal J_Y$, and the sequence $0\to\mathcal J_X\to\mathcal D/\mathcal J_Z\to\mathcal D/\mathcal J_Y\to 0$ is exact. | [`closedCover_kernels`](FlatCover.lean#L384) |
| The rank at any point of $Z$ is an isomorphism $K_0(C^\infty(S^1)/I_Z)\cong\mathbb{Z}$, and the ranks at the two endpoints are an isomorphism $K_0(C^\infty(S^1)/I_Y)\cong\mathbb{Z}^2$. In terms of the ranks the restriction map between these groups is $n\mapsto(n,n)$. | [`kZero_arc_functions`](ArcFunctions.lean#L294) |
| The evaluation at any point of $Z$ induces an isomorphism $K_{\mathbb{C},0}(\mathcal D/\mathcal J_Z)\cong K_{\mathbb{C},0}(\mathcal B)$, and the evaluations at the two endpoints induce an isomorphism $K_{\mathbb{C},0}(\mathcal D/\mathcal J_Y)\cong K_{\mathbb{C},0}(\mathcal B)^2$. The first group is infinite cyclic, and the class of the constant family $e_h$ is a generator. The second group is free abelian of rank two. Let $\chi_1$ and $\chi_2$ be smooth functions on the circle such that $\chi_1$ is $1$ near the first endpoint and $0$ near the second one, and $\chi_2$ is $0$ near the first endpoint and $1$ near the second one. The families $\chi_1(x)e_h(u,v)$ and $\chi_2(x)e_h(u,v)$ define idempotents of $\mathcal D/\mathcal J_Y$, and the classes of these two idempotents are a basis. In terms of these generators the restriction map is $n\mapsto(n,n)$. | [`kZero_arc_kernels`](ArcKernels.lean#L465) |
| Let $C$ be a set of finitely many points $p_1,\dots,p_m$ of the circle, which are different from each other. There are smooth functions $\chi_i$ on the circle such that $\chi_i$ is $1$ near $p_i$ and $0$ near the other points. For all such functions the families $\chi_i(x)e_h(u,v)$ define idempotents of $\mathcal D/\mathcal J_C$, and the classes of these idempotents are a basis of $K_{\mathbb{C},0}(\mathcal D/\mathcal J_C)$. | [`exists_point_cutoff`](ArcKernels.lean#L530), [`sum_zsmul_cutoff_bijective`](ArcKernels.lean#L336) |
| A function in $C^\infty(S^1)$ is flat at all points of $Z$ if and only if it vanishes on $Z$. A family in $\mathcal D$ is flat at all points $(x,u,v)$ with $x\in Z$ if and only if it vanishes at these points. | [`mem_flatFunctionIdeal_iff_eq_zero`](Arc.lean#L265), [`mem_flatKernels_iff_eq_zero`](Arc.lean#L278) |

Some of the theorems are more general. The exact sequences are proved for every closed subset $Z$ of the circle, where
$Y$ is its boundary and $X$ is the complement of its interior. The statements in the last row are proved for every set
$Z$ which is contained in the closure of its interior.

The computations of $K_{\mathbb{C},0}$ for the kernels on the line and on the circle and for compact operators are
applications of an algebraic theorem, [`zsmul_relCls_bijective`](FiniteRankApproximation.lean#L379), which is explained
in step 1 of [the argument](#the-argument). Step 7 uses a version for finite products,
[`sum_zsmul_single_bijective`](FinitePowers.lean#L96).

[KernelKZero.lean](../KernelKZero.lean) names the results of the manuscript to which the main theorems correspond (see
the [overview](../README.md#source-of-the-statements)).

## Definitions

- `lineKernels` is the algebra $\mathcal B$, and `kernelFamilies Γ` is the algebra $\mathcal D$ if `Γ` is the subgroup
  $\mathbb{Z}T$ of $\mathbb{R}$. Both are defined in the library
  [SmoothKernels](../SmoothKernels/README.md#definitions). `circleKernels T` ([CircleKernels](CircleKernels.lean)) is
  the algebra $\mathcal S$. It consists of the functions on $S^1\times S^1$ which are smooth as periodic functions on
  the plane.
- `scalarRelKZero D` is the group $K_{\mathbb{C},0}(D)$. It is defined in the library
  [EndpointMatrices](../EndpointMatrices/README.md) with the group $K_0$ of
  [BanachK](../BanachK/README.md#definitions). `relCls x hx` is the class of an idempotent `x` of `D`, where `hx` is
  the proof that `x` is an idempotent ([FiniteRankApproximation](FiniteRankApproximation.lean)). A homomorphism `f` of
  algebras induces the homomorphism `scalarRelMap f`.
- `rankOneKernel h` and `circleRankOne h` are the kernels $e_h$ on the line and on the circle. Functions $h$ with
  $\int\lvert h\rvert^2=1$ exist (`exists_normalized_testFunction`, `exists_normalized_circleFunction`).
- `compactOperators H` ([CompactOperators](CompactOperators.lean)) is the algebra of the compact operators on $H$.
  `lineOperator` and `circleOperator T` ([OperatorInclusion](OperatorInclusion.lean)) are the homomorphisms from
  $\mathcal B$ and $\mathcal S$ to the compact operators on $L^2(\mathbb{R})$ and $L^2(S^1)$.
- `arc T a b` ([Arc](Arc.lean)) is the image of the interval $[a,b]$ in the circle. For $a\lt b\lt a+T$ it is a closed
  arc whose boundary consists of the images $[a]$ and $[b]$ of $a$ and $b$ (`frontier_arc`), and these two points are
  different (`coe_left_ne_coe_right`). Every closed connected subset of the circle which has more than one point and is
  different from the circle is such an arc (`exists_eq_arc_iff`).
- `flatFunctionIdeal Γ C` and `FunctionQuotient Γ C` ([FlatCover](FlatCover.lean)) are the ideal $I_C$ and the algebra
  $C^\infty(S^1)/I_C$. `flatKernels Γ C` and `KernelQuotient Γ C` are the ideal $\mathcal J_C$ and the algebra
  $\mathcal D/\mathcal J_C$.
- `rankAt` ([ArcFunctions](ArcFunctions.lean)) is the rank at a point of $C$. It sends the class of an idempotent
  matrix over $C^\infty(S^1)/I_C$ to the rank of its value at this point.

## The argument

1. **Finite rank.** Let $D$ be a complex algebra, possibly without unit. Let $e\ne 0$ be an idempotent of $D$ with
   $eDe=\mathbb{C}e$, and let $F$ be the linear span of the products $xey$. Suppose that every square matrix over $D$
   is a sum $G+S$ such that the entries of $G$ belong to $F$ and $1+S$ is invertible over $\mathbb{C}\oplus D$. Then
   $n\mapsto n[e]$ is an isomorphism $\mathbb{Z}\cong K_{\mathbb{C},0}(D)$. In the proof two idempotent
   matrices, which can have different sizes, are called equivalent if they are equal to $UV$ and $VU$ for some matrices
   $U$ and $V$. Equivalent matrices have the same class in $K_0$.
   - The class $[e]$ is a generator. Let $P$ be an idempotent matrix over $\mathbb{C}\oplus D$ with the scalar
     part $p$. The matrix $u=pP+(1-p)(1-P)$ satisfies $uP=pu$, and its scalar part is $1$. So $u=(1+G)s$, where
     $G$ is a matrix over $F$ and $s$ is invertible. The matrix $P'=sPs^{-1}$ satisfies $(1+G)P'=p(1+G)$. So
     $P'-p=pG-GP'$ is a matrix over $F$.
   - Every matrix over $F$ is a product $AB$ such that $A=A\Lambda$ and $B=\Lambda B$, where $\Lambda$ is a
     diagonal matrix with all diagonal entries equal to $e$. Let $P'-p=AB$. Let $\alpha$ be the matrix with the
     block $pP'$ above the block $BP'$, and let $\beta$ be the matrix with the block $P'p$ to the left of the
     block $P'A$. Then $\beta\alpha=P'$. So $P'$ is equivalent to the idempotent matrix $\Theta=\alpha\beta$.
     Let $Q=\mathrm{diag}(p,\Lambda)$. Then $Q\Theta=\Theta Q=\Theta$, and the entries of $Q-\Theta$ belong to
     $F$. Hence $[P]-[p]=[P']-[p]=[\Lambda]-[Q-\Theta]$.
   - An idempotent matrix $E=AB$ over $F$ with $A=A\Lambda$ and $B=\Lambda B$ is equivalent to the matrix $BEA$.
     The entries of $BEA$ belong to $eDe=\mathbb{C}e$, so the class of $E$ is a multiple of $[e]$. With
     $E=Q-\Theta$ it follows that $[P]-[p]$ is a multiple of $[e]$
     ([MinimalIdempotents](MinimalIdempotents.lean)).
   - The class $[e]$ has infinite order. This is true for every nonzero idempotent of a ring over which
     one-sided inverses of square matrices are two-sided. To see that $\mathbb{C}\oplus D$ has this property, it
     suffices as above to consider matrices $1+G$ where $G$ is a matrix over $F$. Let $G=AB$ with $A=A\Lambda$
     and $B=\Lambda B$ as above. If $(1+AB)c=1$, then $(1+BA)(1-BcA)=1$. Here $BA=Me$ and $BcA=-Ne$ for complex
     matrices $M$ and $N$, and the equation says that $M+N+MN=0$. So $(1+M)(1+N)=1$. Since $M$ and $N$ are
     complex matrices, also $(1+N)(1+M)=1$, and hence $(1-BcA)(1+BA)=1$. Then $1-A(1-BcA)B$ is a left inverse of
     $1+AB$, so $c(1+AB)=1$ ([FiniteRankApproximation](FiniteRankApproximation.lean)).
2. **Small kernels.** Let $S$ be a square matrix of smooth kernels on the line which vanishes outside a given
   square of the plane. If $S$ is small enough in the maximum norm, then $1+S$ is invertible. The inverse is
   $1+S'$, where $S'$ is the continuous solution of the integral equation
   $S'(u,v)+S(u,v)+\int S(u,w)S'(w,v)dw=0$.
   - In this equation $v$ is a parameter, and for families of kernels the variable $x$ is a parameter too. The
     integral operator acts on continuous functions of $u$ on a compact interval, and it is a smooth function of
     the parameters with values in a Banach algebra. So the solution is smooth in the parameters, and by the
     equation it is smooth in all variables ([IntegralEquation](IntegralEquation.lean),
     [MatrixEquation](MatrixEquation.lean)).
   - Two continuous solutions are equal. So $S'$ vanishes outside the same square as $S$, and for families of
     kernels over the circle it is periodic in the variable of the circle. For kernels on the circle one
     integrates over one period. Then $S'$ is periodic in $v$ for the same reason, and by the equation it is
     periodic in $u$.
   - If $S$ is small enough, then $S'$ is so small that $1+S'$ has a right inverse for the same reason.
     Therefore $1+S$ is invertible ([QuasiInverse](QuasiInverse.lean), [CircleKernelKZero](CircleKernelKZero.lean)).
3. **The line, the circle and compact operators.** By the theorem of Stone and Weierstrass every smooth kernel is a
   uniform limit of finite sums of products $f(u)g(v)$ of smooth functions. For a kernel on the line one multiplies
   the functions $f$ and $g$ by a cutoff function, so that all these sums vanish outside a fixed square. The products
   belong to $F$ for $e=e_h$. So the assumption in 1 is satisfied by 2 ([LineKernelKZero](LineKernelKZero.lean),
   [CircleKernelKZero](CircleKernelKZero.lean)). For compact operators it follows from the approximation by operators
   of finite rank ([CompactOperators](CompactOperators.lean)). The homomorphism to the compact operators sends $e_h$ to
   the orthogonal projection to $\mathbb{C}h$. So it sends a generator to a generator
   ([OperatorInclusion](OperatorInclusion.lean)).
4. **Exact sequences.** Let $f$ be a smooth function which is flat on the boundary of $Z$. The function which is equal
   to $f$ on $Z$ and vanishes outside $Z$ is smooth. It belongs to $I_X$, and its difference from $f$ belongs to
   $I_Z$. For families of kernels one uses the set $Z\times\mathbb{R}^2$ in the same way
   ([FlatCover](FlatCover.lean)).
5. **Functions.** From now on let $a\lt b\lt a+T$, let $Z$ be the image of the interval $[a,b]$ in the circle, and let
   $Y$ be the set of its two endpoints. The algebra $C^\infty(S^1)/I_Z$ is isomorphic to the algebra of the smooth
   functions on $[a,b]$, and by Borel's lemma $C^\infty(S^1)/I_Y\cong\mathbb{C}[[y]]^2$. By the library
   [EndpointMatrices](../EndpointMatrices/README.md) an idempotent matrix over the algebra of the smooth functions on
   $[a,b]$ is determined up to equivalence by the rank of its value at any point, and an idempotent matrix over
   $\mathbb{C}[[y]]$ by the rank of the matrix of its constant coefficients ([ArcFunctions](ArcFunctions.lean)).
6. **Families of kernels over the arc.** For a real number $x$ let $[x]$ be its image in $S^1$. There is a smooth real
   function $g$ on the circle with $g([x])=x$ for all $x\in[a,b]$. For $t\in[0,1]$ let $\varphi_t(y)=[a+t(g(y)-a)]$.
   The maps $\varphi_t$ send $Z$ to $Z$, and on $Z$ the map $\varphi_1$ is the identity and $\varphi_0$ is constant. So
   $\varphi_t$ defines a pullback on $\mathcal D/\mathcal J_Z$. All pullbacks of a family of kernels vanish outside the
   same square of the variables $u$ and $v$, and they depend continuously on $t$ in the maximum norm.
   - Let $P$ be an idempotent matrix over $\mathbb{C}\oplus\mathcal D/\mathcal J_Z$, and let $P_t$ be its pullback
     under $\varphi_t$. Then $P_tP_s+(1-P_t)(1-P_s)=1+(P_t-P_s)(2P_s-1)$. The matrix $(P_t-P_s)(2P_s-1)$ is the image
     of a matrix of families of kernels which vanish outside a fixed square, and the values of these families
     are small if $t$ is close to $s$. So by 2 the matrix $P_tP_s+(1-P_t)(1-P_s)$ is invertible, and it
     conjugates $P_s$ to $P_t$. Since $[0,1]$ is connected, $P$ and $P_0$ have the same class.
   - So the constant families induce an isomorphism
     $K_{\mathbb{C},0}(\mathcal B)\cong K_{\mathbb{C},0}(\mathcal D/\mathcal J_Z)$, and its inverse is induced by the
     evaluation at $[a]$ ([Homotopy](Homotopy.lean), [Pullback](Pullback.lean), [ArcKernels](ArcKernels.lean)).
7. **Families of kernels over the endpoints.** By the library [KernelJets](../KernelJets/README.md) the evaluations at
   the two endpoints induce an isomorphism
   $K_{\mathbb{C},0}(\mathcal D/\mathcal J_Y)\cong K_{\mathbb{C},0}(\mathcal B^2)$. The argument in 1 also works if one
   uses the two idempotents $(e_h,0)$ and $(0,e_h)$ of $\mathcal B^2$ together. Then $F$ is the linear span of the
   products $xey$ for both idempotents $e$, and the matrix $BEA$ splits into two blocks. So the classes of the two
   idempotents generate the group $K_{\mathbb{C},0}(\mathcal B^2)$. The two projections $\mathcal B^2\to\mathcal B$
   show that they are independent ([FinitePowers](FinitePowers.lean)). The same argument works for finitely many
   points.

## Scope

The group $K_{\mathbb{C},0}(D)$ is defined as the kernel of $K_0(\mathbb{C}\oplus D)\to K_0(\mathbb{C})$, and the
library does not compare it with K-theory spectra. The negative K-groups of these algebras are not formalized. Smooth
functions on a circle are defined as smooth periodic functions on the line, and the library does not compare them with
the smooth functions on the circle as a manifold in Mathlib.
