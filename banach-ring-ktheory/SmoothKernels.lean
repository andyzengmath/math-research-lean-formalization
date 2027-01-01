module

public import SmoothKernels.FlatKernels
public import SmoothKernels.FormalKernels

/-!
# H-unitality of algebras of smooth kernels

This library proves Theorem 3.3 of the paper *Negative algebraic K-theory of smooth kernel
algebras*: the algebras `𝓑`, `𝓓`, `𝓙_C`, `𝓓_C` and `𝓣` of smooth kernels, which are described below,
are H-unital over `ℚ`, and more generally over every field `k` with an algebra structure
`Algebra k ℂ`. For H-unital algebras see the library `HUnital`.

**The algebras.**

* `lineKernels`: the algebra `𝓑 = C_c^∞(ℝ × ℝ)` with the product
  `(K L)(u, v) = ∫ K(u, w) L(w, v) dw`.
* `kernelFamilies Γ`: the algebra `𝓓` of the smooth functions `K(x, u, v)` on `(B ⧸ Γ) × ℝ × ℝ`
  which vanish outside `(B ⧸ Γ) × [-R, R] × [-R, R]` for some `R`, with the same product at every
  point `x`. Here `B` is a real normed space of finite dimension and `Γ` is a subgroup of `B`. For
  `B = ℝ` and `Γ = ℤ T` with `T > 0` this is `C_c^∞(S¹ × ℝ × ℝ)`, see
  `mem_kernelFamilies_addCircle`.
* `flatKernels Γ C`: the ideal `𝓙_C` of the families which vanish with all their derivatives at the
  points with `x ∈ C`, for a subset `C` of `B ⧸ Γ`. The quotient `𝓓_C = 𝓓 / 𝓙_C` is
  `kernelFamilies Γ ⧸ (flatKernels Γ C).toSubmodule`.
* `formalKernels`: the algebra `𝓣` of the formal power series `∑ K_j y ^ j` whose coefficients are
  kernels on the line with a common bounded support, with the product of power series
  `(K L)_n = ∑_{i + j = n} K_i L_j`.

**Theorem 3.3.** Let `C` be closed. The paper calls this set `T`, but here `T` is the period.

* The algebras `𝓙_C`, `𝓓` and `𝓓_C`: `isHUnital_flatKernels`, `isHUnital_kernelFamilies` and
  `isHUnital_kernelFamilies_quotient`. All three for the circle: `isHUnital_addCircle`.
* The algebra `𝓑`: `isHUnital_lineKernels`.
* The algebra `𝓣`: `isHUnital_formalKernels`.

**The proof.** By `isHUnital_of_leftFactor_ideal` it suffices to write finitely many given elements
as `K_i = h Y_i`, where `h` is one element, the `Y_i` belong to a right ideal, and the
multiplication by `h` from the left is injective on this ideal. The paper finds such a factorization
with orthonormal systems of smooth functions. Here, for kernels on the line, `Y_i = Q_c K_i` for a
differential operator `Q_c = ∑ (-1) ^ k c_k (d/du) ^ (2k)` of infinite order (`evenOp`), as in the
factorization theorem of Dixmier and Malliavin. The numbers `0 < c_k ≤ 1 / (2k)!` are chosen for the
given kernels, so small that, for every `i` and `v`, the term with the index `k` of the series
`Q_c K_i` is bounded by `(1 / 2) ^ k` for all large `k`, uniformly in `u`. The inverse of the symbol
`∑ c_k (2πξ) ^ (2k)` of `Q_c` decreases rapidly. So its Fourier transform `E` is a smooth function
(`fundamentalSolution`), and `K_i(u, v) = ∫ E(w - u) (Q_c K_i)(w, v) dw`. The kernel `h(u, w)` is
`E(w - u)` with a cutoff in both variables. See `exists_kernel_division`. For formal power series
this is done for all coefficients at once. For flat families one first chooses a smooth function `ρ`
on the base which is flat on `C` and positive outside `C`, such that the quotients `K_i / ρ²`, with
the value zero on `C`, are smooth. Then `K_i = (ρ h) (ρ Y_i)` with `Y_i = Q_c (K_i / ρ²)`.
-/
