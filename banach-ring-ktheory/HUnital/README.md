# H-unital algebras

Let $D$ be an algebra over a field $k$, possibly without unit. Its bar complex has the tensor power
$D^{\otimes m}$ over $k$ in degree $m\ge 1$ and zero in degree $0$, with the differential

$$
b(d_1\otimes\cdots\otimes d_m)=\sum_{j=1}^{m-1}(-1)^{j-1}d_1\otimes\cdots\otimes d_jd_{j+1}\otimes\cdots\otimes d_m.
$$

The algebra $D$ is H-unital over $k$ if this complex is acyclic. A theorem of Suslin and Wodzicki says that an
algebra over $\mathbb{Q}$ satisfies excision in algebraic K-theory if and only if it is H-unital over
$\mathbb{Q}$
([*Excision in algebraic K-theory*](https://doi.org/10.2307/2946546), Ann. of Math. 136 (1992), 51–122). This
theorem is not formalized here. The library proves criteria for H-unitality and excision for the bar complex. It
applies one of the criteria, the one on common left factors, to ideals of flat functions, which are smooth
functions that vanish with all their derivatives on a closed set, and to the algebra of rapidly decreasing
matrices.

## Results

The declarations below are in the `HUnital` namespace.

| Algebra | Lean declaration |
| --- | --- |
| Let $V$ be a subspace of $D$, and let $v=\sum_ie_i\theta_i(v)$ on $V$ for finitely many elements $e_i$ of $D$ and linear maps $\theta_i:V\to D$. Then the insertion $H(v\otimes y)=\sum_ie_i\otimes\theta_i(v)\otimes y$ satisfies $bHz+Hbz=z$ for every linear combination $z$ of pure tensors $v\otimes d\otimes\cdots$ with $v,vd\in V$ and $\theta_i(vd)=\theta_i(v)d$. For $z\in V$, a tensor of length one, $bHz=z$. | [`barDiff_insertion_add`](Insertion.lean#L97), [`barDiff_insertion_zero`](Insertion.lean#L84) |
| If there is such an insertion for every cycle, then $D$ is H-unital. | [`isHUnital_of_insertion`](Insertion.lean#L139) |
| If every finite subset of $D$ lies in a right ideal $D_0$ with a right $D$-linear map $\Phi:D_0\to D\otimes D$ such that $\mu(\Phi(x))=x$ for the multiplication $\mu$, then $D$ is H-unital. | [`isHUnital_of_splitting`](Insertion.lean#L207) |
| If every finite subset of $D$ lies in $xD$ for an element $x$ such that $y\mapsto xy$ is injective, then $D$ is H-unital. | [`isHUnital_of_leftFactor`](Insertion.lean#L254) |
| Let $J$ be an H-unital ideal of $E$. Then the map from the bar complex of $E$ to that of $E/J$ is a quasi-isomorphism. Hence $E$ is H-unital if and only if $E/J$ is. | [`quasiIso_barComplexMap`](Excision.lean#L166), [`IsHUnital.of_extension`](Excision.lean#L197), [`IsHUnital.of_quotient`](Excision.lean#L203) |
| A criterion for right ideals, see [below](#right-ideals-with-multipliers). | [`isHUnital_of_multiplier`](Multiplier.lean#L35) |

| Flat functions | Lean declaration |
| --- | --- |
| Let $C$ be a closed subset of a real vector space $B$ of finite dimension, and let $P$ be another such space. For countably many smooth functions $F_\ell$ on $B\times P$ which are flat along $C\times P$ there is a smooth function $\rho\ge 0$ on $B$, flat on $C$ and positive outside $C$, such that for every integer $s\ge 0$ all quotients $F_\ell/\rho^s$, extended by zero, are smooth and flat along $C\times P$. They are nonzero at the same points as $F_\ell$. | [`exists_flat_divisor`](FlatDivision.lean#L329) |
| The same for the quotient of $B$ by a subgroup, for example for the circle. | [`exists_flat_divisor_quotient`](FlatDivision.lean#L368) |
| The ideal of the smooth functions on $B$ which are flat on $C$ is H-unital, and so is the corresponding ideal for the quotient of $B$ by a subgroup. | [`isHUnital_flatFunctions`](FlatIdeals.lean#L111), [`isHUnital_flatFunctionsQuotient`](FlatIdeals.lean#L147), [`isHUnital_flatFunctions_addCircle`](FlatIdeals.lean#L175) |
| The ideal of the smooth functions on $[a,b]$ which are flat at both endpoints is H-unital, and so is the kernel of the Taylor map in [EndpointMatrices](../EndpointMatrices/README.md) for every family of intervals. | [`isHUnital_intervalFlatIdeal`](IntervalIdeal.lean#L162), [`isHUnital_flatIdeal`](IntervalIdeal.lean#L171) |

| Rapidly decreasing matrices | Lean declaration |
| --- | --- |
| The matrices $b=(b_{ij})$ with $i,j\ge 0$ for which $q_r(b)=\sup_{i,j}(1+i+j)^r\lvert b_{ij}\rvert$ is finite for every real number $r$ form an algebra $\mathscr{S}$ with involution. There is a constant $c_0$ with $q_r(bc)\le c_0q_{r+2}(b)q_{r+2}(c)$ for every real number $r\ge 0$. | [`rapidMatrices`](RapidMatrices.lean#L58), [`rapidMatrices.rapidSeminorm_mul_le`](RapidMatrices.lean#L184) |
| The algebra $\mathscr{S}$ acts on $\ell^2$ by compact operators, and this action is an injective homomorphism of algebras with involution. | [`rapidMatrices.operatorHom`](RapidOperators.lean#L126), [`rapidMatrices.operatorHom_injective`](RapidOperators.lean#L146), [`rapidMatrices.isCompactOperator_toOperator`](RapidOperators.lean#L87) |
| The algebra $\mathscr{S}$ is H-unital, and so is $\mathscr{S}\otimes_{\mathbb{C}}A$ for every complex algebra $A$ with unit, for example for polynomials in finitely many ordinary and Laurent variables. | [`isHUnital_rapidMatrices`](RapidMatrices.lean#L343), [`isHUnital_rapidMatrices_tensorProduct`](RapidMatrices.lean#L373), [`isHUnital_rapidMatrices_polynomial`](RapidMatrices.lean#L381) |

In the statements on H-unitality in the last two tables all functions and matrices are complex, and H-unitality
holds over every subfield of $\mathbb{C}$, in particular over $\mathbb{Q}$. In the two theorems on division the
functions may have values in any real normed space.

[HUnital.lean](../HUnital.lean) gives the numbers of the main theorems in the manuscripts from which they are
taken (see the [overview](../README.md#source-of-the-statements)).

### Right ideals with multipliers

`isHUnital_of_multiplier` is about a right ideal $J$ of an algebra $D$ and has two hypotheses.

- Every finite subset of $D$ lies in a right ideal $D_0$ with elements $f_1,\dots,f_N$ of $D$ and right $D$-linear
  maps $\Phi_1,\dots,\Phi_N:D_0\to D$ such that $x=\sum_if_i\Phi_i(x)$ for all $x\in D_0$.
- For every finite subset $P$ of $J$ there is a linear map $T:D\to J$, injective on $J$, with $T(b)d=T(bd)$ and
  $T(f)T(g)=T(T(fg))$, such that every element of $P$ is $T(T(b))$ for some $b\in J$.

Then $J$ is H-unital. The intended example is the convolution algebra $D$ of a Hausdorff Lie groupoid, with the
ideal $J$ of the functions which are flat over a closed invariant subset $Z$ of the base. In this case the first
hypothesis is a theorem of Francis
([*H-unitality of smooth groupoid algebras*](https://arxiv.org/abs/2307.00232), J. Noncommut. Geom. 19 (2025),
1249–1285). The second one is an additional condition. It is satisfied if for every finite subset $P$ of $J$ there
is a smooth invariant function $\rho\ge 0$ on the base, flat on $Z$ and positive outside $Z$, such that every
element of $P$ is $\rho^2b$ for some $b\in J$. Here $\rho$ is pulled back to the groupoid, and $T$ is the
multiplication by $\rho$. Lie groupoids are not formalized here.

## Definitions

- `barComplex k D` and `IsHUnital k D` ([BarComplex](BarComplex.lean)) are the bar complex and its acyclicity. In
  terms of elements, $D$ is H-unital if every cycle in $D^{\otimes m}$ with $m\ge 1$ is a boundary
  (`isHUnital_iff`). The formula for the differential is `barDiff_tprod`.
- `IsFlatOn f A` ([FlatDivision](FlatDivision.lean)) says that all derivatives of $f$, including $f$ itself, vanish
  on $A$. For a smooth function this means that all partial derivatives of all orders vanish on $A$
  (`isFlatOn_iff_partialDeriv`).
- The ideals of flat functions are `flatFunctions C` for a subset $C$ of $B$ and `flatFunctionsQuotient Γ C` for a
  subset of the quotient by a subgroup $\Gamma$ ([FlatIdeals](FlatIdeals.lean)). A function on the quotient is
  regarded as a periodic function on $B$. On the line and on the circle, a smooth function $f$ belongs to the ideal
  if and only if $f^{(j)}(x)=0$ for all $x\in C$ and $j\ge 0$ (`mem_flatFunctions_real`,
  `mem_flatFunctionsQuotient_addCircle`).
- `intervalFlatIdeal` ([IntervalIdeal](IntervalIdeal.lean)) is the ideal of the functions on $[a,b]$ which are flat
  at both endpoints. The derivatives at the endpoints can be computed with every smooth extension
  (`mem_intervalFlatIdeal_iff`).
- For `rapidMatrices` ([RapidMatrices](RapidMatrices.lean)) it is enough to consider integers $r\ge 0$
  (`mem_rapidMatrices_iff`). The entries of a product are the sums of the absolutely convergent series
  $\sum_kb_{ik}c_{kj}$.

## The argument

1. **Insertion.** The differential is zero on $D$, and $b(d\otimes x)=d\cdot x-d\otimes b(x)$ for $x$ of positive
   length, where $d\cdot x$ multiplies the first factor of $x$ by $d$. In Lean this recursion is the definition
   ([BarComplex](BarComplex.lean)). The formulas for $bH+Hb$ follow from it ([Insertion](Insertion.lean)). For the
   third result in the first table, let $z$ be a cycle. Its first factors lie in one of the right ideals $D_0$, and
   $(\Phi\otimes\mathrm{id})(z)$ has the boundary $z$, because $\Phi$ is right $D$-linear. In the fourth result
   take $D_0=xD$ and $\Phi(xy)=x\otimes y$.
2. **Excision for the bar complex.** For a right module $N$ over $D$ consider the complex
   $\cdots\to N\otimes D^{\otimes 2}\to N\otimes D\to N\to 0$ ([ModuleComplex](ModuleComplex.lean)). For $N=D$ it is
   the bar complex, shifted by one degree. There are two steps, each an induction on the degree for all modules at
   once ([IdealComplex](IdealComplex.lean)). Let $J$ be H-unital. First, if the complex of a module over $E$ is
   exact for the restricted action of $J$, then it is exact for $E$. Second, let $N$ be a module over $Q=E/J$. A
   cycle in $N\otimes E^{\otimes m}$ whose image in $N\otimes Q^{\otimes m}$ is zero is the boundary of an element
   whose image is zero. For $N=k$ with the zero action this says that the kernel of the map between the bar
   complexes is acyclic ([Excision](Excision.lean)).
3. **A sequence.** Let $0\lt t_n\le 1$ be numbers which tend to zero. For countably many sequences which are
   $O(t_n^R)$ for every $R$ there is a positive sequence $\varepsilon_n$ with the same property such that all of
   them are $O(\varepsilon_n^N)$ for every $N$ ([RapidSequence](RapidSequence.lean)).
4. **Flat functions.** For empty $C$ take $\rho=1$. Otherwise, by the mean value inequality, a flat function and its
   derivatives are bounded by multiples of every power of the distance from $C$, uniformly on bounded sets. For every
   function, every order $j$ and every radius $k=0,1,2,\ldots$, consider the suprema of the norm of the derivative
   over the points of norm at most $k$ at distance at most $3t_n$ from $C$, where $t_n=2^{-n}$. The supremum is zero
   if there are no such points. Apply 3 to these sequences. There are smooth functions $\chi_n\ge 0$ which vanish
   near $C$ and are $1$ at distance at least $3t_n/2$, with derivatives of order $j$ bounded by $c_jt_n^{-j}$
   ([Cutoff](Cutoff.lean)). The function $\rho=\sum_n\varepsilon_n\chi_n$ is the divisor
   ([FlatDivision](FlatDivision.lean)). The quotients are smooth because the derivatives of the given functions are
   locally $O(\rho^N)$ for every $N$, and this property passes from $f$ to $f/\rho$ ([Division](Division.lean)). For
   finitely many flat functions on $B$, the divisor $\rho$ is a common left factor as in the fourth result on
   algebras ([FlatIdeals](FlatIdeals.lean), [IntervalIdeal](IntervalIdeal.lean)).
5. **Rapidly decreasing matrices.** Apply 3 with $t_i=1/(1+i)$ to the sequences
   $\sup_j(1+j)^q\lvert b_{ij}\rvert$ for finitely many matrices $b$ and all integers $q\ge 0$. The diagonal matrix
   with the entries $\varepsilon_i$ is a common left factor ([RapidMatrices](RapidMatrices.lean)). The operator of a
   matrix is an absolutely convergent sum of operators of rank one, and therefore compact
   ([RapidOperators](RapidOperators.lean)).
6. **Right ideals with multipliers.** For a finite subset $P$ of $J$ write its elements as $T(T(b))$, and choose
   $D_0$, $f_i$ and $\Phi_i$ for the elements $b$. The right ideal $T(T(D_0\cap J))$ contains $P$, and
   $T(T(b))\mapsto\sum_iT(f_i)\otimes T(\Phi_i(b))$ is a map as in the third result on algebras
   ([Multiplier](Multiplier.lean)).

## Scope

The library contains no algebraic K-theory. The theorem of Suslin and Wodzicki and convolution algebras of groupoids
are not formalized. Algebras of smooth kernels are in the library [SmoothKernels](../SmoothKernels/README.md). For a
technical reason, the algebras $J$, $E$ and $E/J$ in the
results on excision must belong to the same universe of types.
