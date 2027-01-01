module

public import KernelJets.JetKZero
public import KernelJets.Scalars

/-!
# Taylor series of smooth kernels

This library proves Lemma A.3, Corollary A.4, Proposition A.5 and Proposition A.6 of the paper
*Negative algebraic K-theory of smooth kernel algebras*. They are about Taylor series of smooth
functions on a circle and on an interval, about Taylor series of smooth families of kernels at
finitely many points of a circle, and about the group `K_{ℂ,0}` of the algebra of these series of
kernels.

**The algebras.** The algebras of kernels are those of the library `SmoothKernels`: the algebra
`𝓑 = C_c^∞(ℝ × ℝ)` of kernels on the line (`lineKernels`), the algebra `𝓓 = C_c^∞(S¹ × ℝ × ℝ)` of
families of kernels (`kernelFamilies Γ`, where the circle is `ℝ ⧸ Γ` with `Γ = ℤ T` and `T > 0`),
and the algebra `𝓣` of formal power series of kernels with a common bounded support
(`formalKernels`). New are

* `LocalParam Γ p`: the coordinates at the point `p` of the circle `ℝ ⧸ Γ`. A coordinate is given by
  its inverse function near `0`, that is, by a smooth function `ψ` on the line such that `ψ 0`
  represents `p` and `ψ' 0 ≠ 0`.
* `smoothFunctions Γ`: the algebra of the smooth functions on `ℝ ⧸ Γ`.
* `scalarTaylor ψ`: the Taylor series of the functions in this algebra at the point `p`, in the
  coordinate `ψ`, as a homomorphism of algebras to `ℂ⟦X⟧`.
* `jetKernels p`: the algebra `𝓓_Y = 𝓓 / 𝓙_Y` for the set `Y` of the points `p i`, where `𝓙_Y` is
  the ideal of the families of kernels which vanish with all their derivatives at the points of `Y`.
* `quotientJets ψ`: the homomorphism of algebras from `𝓓_Y` to `𝓣ᵐ` which is given by the Taylor
  series at the points `p i`, in the coordinates `ψ i`. Here `m` is the number of the points.
* `evalZero p`: the evaluation `ev₀ : 𝓓_Y → 𝓑ᵐ` at the points `p i`.
* `scalarRelMap f`: the homomorphism `K_{ℂ,0}(D) → K_{ℂ,0}(E)` which is induced by a homomorphism
  `f : D → E` of complex algebras, possibly without unit. Here `K_{ℂ,0}(D)` is the kernel of
  `K₀(ℂ ⊕ D) → K₀(ℂ)`.

**The results.**

* Lemma A.3, Borel's lemma with parameters and common support: `exists_contDiff_taylor_eq`. Let
  `a 0, a 1, …` be smooth functions on a real normed space `P` with support in one compact set `K`.
  For every neighbourhood `U` of `0` in `ℝ` there is a smooth function `F` on `ℝ × P` with compact
  support in `U ×ˢ K` such that `(∂/∂y)ʲ F(0, z) / j! = a j z`.
* Corollary A.4, the Taylor series of smooth functions. At a point of a circle:
  `scalarTaylor_surjective` and `scalarTaylor_eq_zero_iff`. At finitely many points of a circle:
  `scalarTaylor_pi_surjective` and `scalarTaylor_pi_eq_zero_iff`. At the endpoints of an interval:
  `taylorPair_surjective_and_eq_zero_iff`.
* Proposition A.5: for finitely many different points of a circle with given coordinates, the Taylor
  series define an isomorphism of algebras from `𝓓_Y` to `𝓣ᵐ` (`quotientJets_bijective`), and `ev₀`
  has a section which is a homomorphism of algebras (`exists_section`).
* Proposition A.6: `ev₀` induces an isomorphism `K_{ℂ,0}(𝓓_Y) → K_{ℂ,0}(𝓑ᵐ)`
  (`scalarRelMap_evalZero_bijective`).

**The proofs.**

1. For Lemma A.3 one sums a series with the terms `g j y * a j z`, where `g j` is a smooth function
   with compact support and with the Taylor series `y ^ j` at `0`. The functions `g j` are chosen so
   that the series converges with all its derivatives. The sum is multiplied by a cutoff function of
   `y`, so that its support lies in `U ×ˢ K`.
2. At finitely many points of a circle these functions are composed with smooth functions of the
   sine and multiplied by cutoff functions of the cosine, so that they are defined on the whole
   circle (`exists_taylor_eq`).
3. A smooth family of kernels belongs to `𝓙_Y` if and only if all its Taylor coefficients at the
   points of `Y` are zero (`isFlatOn_iff_taylor`, `jets_eq_zero_iff`). The Taylor coefficients of a
   product are computed by differentiation under the integral sign and the Leibniz rule
   (`taylorCoeff_mul`). This gives Proposition A.5.
4. If the constant coefficient of a power series `x` of matrices of kernels is zero, then `1 + x`
   has an inverse `1 + z`. The coefficients of `z` are given by a recursion, and they vanish outside
   the same square as those of `x`. So `z` is a power series of the same kind as `x`
   (`exists_quasiInverse_matrix`). The evaluation and its section induce homomorphisms
   `ℂ ⊕ 𝓓_Y → ℂ ⊕ 𝓑ᵐ` and `ℂ ⊕ 𝓑ᵐ → ℂ ⊕ 𝓓_Y` which are the identity on `ℂ`. Every idempotent matrix
   over `ℂ ⊕ 𝓓_Y` is conjugate to its image under the composition of these two homomorphisms. This
   is shown in the proof of `kZero_map_map_eq_self`, and it gives Proposition A.6.
-/
