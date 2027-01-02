module

public import KernelKZero.MinimalIdempotents
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Minimal idempotents from elements of rank one

Let `D` be a complex algebra without unit and `V` a set, with a map which sends `K` in `D` and `f`
in `V` to an element `K f` of `V`. Suppose that for `f` and `g` in `V` there is an element `t f g`
of `D`, and that

`(t f g) (t f' g') = B g f' • t f g'` and `K (t f g) = t (K f) g`

for a function `B` with complex values. For an algebra of kernels `V` is a space of functions,
`t f g` is the kernel `f(u) g(v)`, and `B g f` is the integral of `g f`. If `B h' h = 1`, then all
elements `t f g` belong to the span of the products `x * t h h' * y` (`tensor_mem_finiteRank`). If
also `t h h' ≠ 0`, then `t h h'` is a minimal idempotent (`isMinimalFamily_tensor`).

For kernels these assumptions are satisfied if `∫ |h|² = 1` and `h'` is the complex conjugate of `h`:
then `B h' h = 1` (`integral_star_mul_self`), and the kernel `h(u) conj (h(v))` is not zero
(`exists_mul_star_ne_zero`).
-/

@[expose] public section

open MeasureTheory

namespace KernelKZero

section Algebra

variable {D V : Type*} [NonUnitalRing D] [Module ℂ D] {t : V → V → D} {B : V → V → ℂ}

theorem isIdempotentElem_tensor (ht : ∀ f g f' g', t f g * t f' g' = B g f' • t f g') {h h' : V}
    (hB : B h' h = 1) : IsIdempotentElem (t h h') := by
  rw [IsIdempotentElem, ht, hB, one_smul]

theorem isMinimalFamily_tensor {act : D → V → V}
    (ht : ∀ f g f' g', t f g * t f' g' = B g f' • t f g')
    (hact : ∀ K f g, K * t f g = t (act K f) g) {h h' : V} (hB : B h' h = 1) (h₀ : t h h' ≠ 0) :
    IsMinimalFamily fun _ : Unit ↦ t h h' where
  idem _ := isIdempotentElem_tensor ht hB
  ne_zero _ := h₀
  corner _ K := ⟨B h' (act K h), by rw [mul_assoc, hact, ht]⟩
  ortho h _ := (h (Subsingleton.elim _ _)).elim

theorem tensor_mem_finiteRank (ht : ∀ f g f' g', t f g * t f' g' = B g f' • t f g') {h h' : V}
    (hB : B h' h = 1) (f g : V) : t f g ∈ finiteRank fun _ : Unit ↦ t h h' :=
  Submodule.subset_span ⟨(), t f h', t h g, by rw [ht, hB, one_smul, ht, hB, one_smul]⟩

end Algebra

section Norm

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {h : M → ℂ}

/-- If `∫ |h|² = 1`, then the integral of `conj (h) h` is `1`. -/
theorem integral_star_mul_self (hh : ∫ u, ‖h u‖ ^ 2 ∂μ = 1) : ∫ u, star (h u) * h u ∂μ = 1 := by
  have h₁ (u : M) : star (h u) * h u = ((‖h u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact Complex.conj_mul' _
  simp only [h₁]
  rw [integral_complex_ofReal, hh, Complex.ofReal_one]

/-- If `∫ |h|² = 1`, then the kernel `h(u) conj (h(v))` is not zero at some point of the diagonal. -/
theorem exists_mul_star_ne_zero (hh : ∫ u, ‖h u‖ ^ 2 ∂μ = 1) : ∃ u, h u * star (h u) ≠ 0 := by
  by_contra! h₀
  have h₁ (u : M) : h u = 0 := by simpa using h₀ u
  simp [h₁] at hh

end Norm

end KernelKZero
