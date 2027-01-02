module

public import KernelKZero.ArcKernels
public import KernelKZero.OperatorInclusion

/-!
# The groups `K₀` of algebras of smooth kernels

This library proves Proposition 3.1, Lemma 3.4, Proposition 3.5 and Proposition B.3 of the paper
*Negative algebraic K-theory of smooth kernel algebras*. They compute the group `K_{ℂ,0}` of the
algebras of smooth kernels on the line and on the circle. For a closed arc of a circle and for its
boundary they compute the group `K₀` of the algebras of smooth functions and the group `K_{ℂ,0}` of
the algebras of smooth families of kernels.

**The algebras.** The circle is `S¹ = ℝ ⧸ ℤ T` with `T > 0`, with the Lebesgue measure. The algebras
`𝓑 = C_c^∞(ℝ × ℝ)` (`lineKernels`) and `𝓓 = C_c^∞(S¹ × ℝ × ℝ)` (`kernelFamilies Γ` for `Γ = ℤ T`)
are those of the library `SmoothKernels`. For a complex algebra `D`, possibly without unit, let
`ℂ ⊕ D` be the algebra `D` with a unit added (`Unitization ℂ D`). The group `K_{ℂ,0}(D)` is the
kernel of `K₀(ℂ ⊕ D) → K₀(ℂ)` (`scalarRelKZero D`), and a homomorphism `f` of algebras induces the
homomorphism `scalarRelMap f` of these groups. New are

* `circleKernels T`: the algebra `C^∞(S¹ × S¹)` of smooth kernels on the circle, with the product
  `(K L)(u, v) = ∫ K(u, w) L(w, v) dw`.
* `rankOneKernel h` and `circleRankOne h`: the kernel `e_h(u, v) = h(u) conj (h(v))` for a smooth
  function `h` on the line, with compact support, or on the circle. It is an idempotent if
  `∫ |h|² = 1`.
* `relCls x hx`: the class in `K_{ℂ,0}(D)` of an idempotent `x` of `D`, where `hx` is the proof that
  `x` is an idempotent.
* `compactOperators H`: the algebra of the compact operators on a Hilbert space `H`.
* `lineOperator` and `circleOperator T`: the homomorphisms from the algebras of smooth kernels to
  the compact operators on `L²(ℝ)` and on `L²(S¹)`. They send a kernel `K` to the operator with
  `(A f)(u) = ∫ K(u, w) f(w) dw` for almost all `u` (`lineOperator_ae`, `circleOperator_ae`), and
  they are injective (`lineOperator_injective`, `circleOperator_injective`).
* `arc T a b`: the image of the interval `[a, b]` in the circle. For `a < b < a + T` it is a closed
  arc `Z`. The complement of its interior is the arc from `b` to `a + T` (`compl_interior_arc`), and
  its boundary `Y` consists of the two points `[a]` and `[b]` (`frontier_arc`). Every closed
  connected subset of the circle which has more than one point and is different from the circle is
  such an arc (`exists_eq_arc_iff`).
* `flatFunctionIdeal Γ C` and `FunctionQuotient Γ C` for a subset `C` of `S¹`: the ideal `I_C` of
  the smooth functions on `S¹` which vanish with all their derivatives on `C`, and the algebra
  `C_C = C^∞(S¹) / I_C`.
* `KernelQuotient Γ C` for a subset `C` of `S¹`: the algebra `𝓓_C = 𝓓 / 𝓙_C`, where `𝓙_C` is the
  ideal of the families of kernels which vanish with all their derivatives on `C`
  (`flatKernels Γ C`).

**The results.**

* Proposition B.3 and the first part of Proposition 3.1. For the line
  (`zsmul_rankOneKernel_bijective`) and for the circle (`zsmul_circleRankOne_bijective`), and for
  every smooth function `h` with `∫ |h|² = 1`, which has compact support in the case of the line,
  the map `n ↦ n [e_h]` is an isomorphism from `ℤ` to the group `K_{ℂ,0}` of the algebra of smooth
  kernels. Such functions `h` exist (`exists_normalized_testFunction`,
  `exists_normalized_circleFunction`).
* The second part of Proposition 3.1. The homomorphisms to the compact operators on `L²(ℝ)` and on
  `L²(S¹)` induce isomorphisms of the groups `K_{ℂ,0}` (`scalarRelMap_lineOperator_bijective`,
  `scalarRelMap_circleOperator_bijective`).
* Lemma 3.4. Let `X` be the complement of the interior of `Z`. Then `I_X ∩ I_Z = 0` and
  `I_X + I_Z = I_Y`, and the sequence `0 → I_X → C_Z → C_Y → 0` is exact (`closedCover_functions`).
  The same is true for the ideals `𝓙_X`, `𝓙_Z` and `𝓙_Y` and the algebras `𝓓_Z` and `𝓓_Y`
  (`closedCover_kernels`). Both theorems are proved for every closed set `Z`, with its boundary `Y`.
* Proposition 3.5 for functions: `kZero_arc_functions`. The rank at any point of `Z` is an
  isomorphism `K₀(C_Z) → ℤ`. The ranks at the two endpoints are an isomorphism `K₀(C_Y) → ℤ²`. The
  restriction map `K₀(C_Z) → K₀(C_Y)` is `n ↦ (n, n)`.
* Proposition 3.5 for families of kernels: `kZero_arc_kernels`. The evaluation at any point of `Z`
  is an isomorphism `K_{ℂ,0}(𝓓_Z) → K_{ℂ,0}(𝓑)`, and the evaluations at the two endpoints are an
  isomorphism `K_{ℂ,0}(𝓓_Y) → K_{ℂ,0}(𝓑)²`. So these groups are isomorphic to `ℤ` and `ℤ²`. Let `h`
  be a smooth function on the line with compact support and with `∫ |h|² = 1`. The class of the
  constant family `e_h` is a generator of `K_{ℂ,0}(𝓓_Z)`. A basis of `K_{ℂ,0}(𝓓_Y)` consists of the
  two endpoint classes. These are the classes of the families `χ(x) e_h(u, v)`, where the smooth
  function `χ` is `1` near one endpoint and `0` near the other one, and they correspond to
  `([e_h], 0)` and `(0, [e_h])`. In terms of these generators the restriction map
  `K_{ℂ,0}(𝓓_Z) → K_{ℂ,0}(𝓓_Y)` is `n ↦ (n, n)`.

**The proofs.**

1. The groups `K_{ℂ,0}` of the kernels and of the compact operators are computed by one algebraic
   theorem (`zsmul_relCls_bijective`). Let `e` be an idempotent of a complex algebra `D` with
   `e D e = ℂ e` and `e ≠ 0`, and let `F` be the linear span of the products `x e y`. Suppose that
   every square matrix over `D` is the sum of a matrix over `F` and a matrix `S` such that `1 + S`
   is invertible. Then every idempotent matrix `P` over `ℂ ⊕ D` is conjugate to an idempotent matrix
   which differs from the scalar part `p` of `P` by a matrix over `F`. This implies that `[P] - [p]`
   is a multiple of `[e]`. The multiples of `[e]` are different from each other, because the ring
   `ℂ ⊕ D` is stably finite.
2. For smooth kernels this assumption is proved by approximation. By the theorem of Stone and
   Weierstrass a kernel is close to a finite sum of products `f(u) g(v)` in the maximum norm. For a
   kernel on the line the functions `f` and `g` are multiplied by a cutoff function, so that all
   these sums vanish outside a fixed square. If `S` is a square matrix of kernels which vanishes
   outside this square and its entries are small, then `1 + S` has an inverse `1 + S'`, where `S'`
   solves an integral equation. The entries of `S'` are smooth kernels, and they depend smoothly on
   parameters if those of `S` do (`exists_solution`, `isQuasiregular_kernelFamilies`). For compact
   operators the assumption follows from the approximation by operators of finite rank.
3. The homomorphism from kernels to compact operators sends `e_h` to the orthogonal projection to
   `ℂ h` (`lineOperator_rankOneKernel`, `circleOperator_circleRankOne`), and the class of this
   projection is a generator as well (`zsmul_operatorTensor_bijective`).
4. Lemma 3.4: a smooth function which is flat on the boundary of `Z` stays smooth if it is replaced
   by zero outside `Z` (`contDiff_indicator_of_isFlatOn`).
5. Proposition 3.5 for functions: the algebra `C_Z` is isomorphic to the algebra of the smooth
   functions on an interval (`arcToInterval_bijective`), and `C_Y` is isomorphic to `ℂ⟦X⟧²` by
   Borel's lemma (`pointsToSeries_bijective`). By the library `EndpointMatrices` an idempotent
   matrix over the algebra of the smooth functions on an interval, or over `ℂ⟦X⟧`, is determined up
   to equivalence by its rank (`idemEquiv_one_of_rank_eval_eq`,
   `idemEquiv_one_of_rank_constantCoeff_eq`).
6. Proposition 3.5 for families of kernels: the arc `Z` is contracted to an endpoint. The pullback
   of a family under the contraction depends continuously on the parameter in the maximum norm, and
   by 2. the image of an idempotent matrix changes only by conjugation
   (`scalarRelMap_eq_of_isQuasiregular`, `scalarRelMap_const_eval`). So the constant families induce
   an isomorphism `K_{ℂ,0}(𝓑) → K_{ℂ,0}(𝓓_Z)`.
7. For `𝓓_Y` the evaluations at the two endpoints induce an isomorphism
   `K_{ℂ,0}(𝓓_Y) → K_{ℂ,0}(𝓑 × 𝓑)` by Proposition A.6 of the paper, which is proved in the library
   `KernelJets`. The argument in 1. is used for the two idempotents `(e_h, 0)` and `(0, e_h)`
   together, and it shows that their classes generate the group `K_{ℂ,0}(𝓑 × 𝓑)`. The two
   projections `𝓑 × 𝓑 → 𝓑` show that these classes are independent (`sum_zsmul_single_bijective`).
-/
