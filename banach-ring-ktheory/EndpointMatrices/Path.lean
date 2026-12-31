module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Smooth paths of invertible complex matrices

If `A` and `B` are invertible, then `det (A + z (B - A))` is a polynomial in `z` which vanishes
neither at `0` nor at `1`. A smooth curve from `0` to `1` in the complex plane which avoids its
finitely many zeros gives a smooth path of invertible matrices from `A` to `B`.
-/

@[expose] public section

open Set Polynomial
open scoped ContDiff

namespace EndpointMatrices

/-- For a polynomial `p` with `p(0) ≠ 0` and `p(1) ≠ 0` there is a real number `s` such that `p` has
no zero on the curve `t ↦ t + s t (1 - t) i`. -/
theorem exists_real_forall_eval_ne_zero {p : ℂ[X]} (h₀ : p.eval 0 ≠ 0) (h₁ : p.eval 1 ≠ 0) :
    ∃ s : ℝ, ∀ t : ℝ, p.eval (t + (s * (t * (1 - t)) : ℝ) * Complex.I) ≠ 0 := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h₀
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (p.roots.toFinset.image fun r ↦ r.im / (r.re * (1 - r.re)))
  refine ⟨s, fun t ht ↦ ?_⟩
  set r : ℂ := t + (s * (t * (1 - t)) : ℝ) * Complex.I with hr
  have hre : r.re = t := by simp [hr]
  have him : r.im = s * (t * (1 - t)) := by simp [hr]
  rcases eq_or_ne (t * (1 - t)) 0 with h | h
  · rcases mul_eq_zero.1 h with rfl | h
    · exact h₀ (by simpa [hr] using ht)
    · obtain rfl : t = 1 := by linarith
      exact h₁ (by simpa [hr] using ht)
  · refine hs (Finset.mem_image.2 ⟨r, by simpa [hp] using ht, ?_⟩)
    rw [hre, him, mul_div_cancel_right₀ _ h]

/-- Two invertible complex matrices are joined by a smooth path of invertible matrices. The path is
defined and invertible on the whole line. -/
theorem exists_contDiff_path {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ} (h : a ≠ b)
    {A B : Matrix n n ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ∃ Γ : ℝ → Matrix n n ℂ, (∀ i j, ContDiff ℝ ∞ fun x ↦ Γ x i j) ∧ Γ a = A ∧ Γ b = B ∧
      ∀ x, (Γ x).det ≠ 0 := by
  set p : ℂ[X] := (A.map C + (X : ℂ[X]) • (B - A).map C).det with hp
  have hdet (z : ℂ) : p.eval z = (A + z • (B - A)).det := by
    rw [hp, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  obtain ⟨s, hs⟩ := exists_real_forall_eval_ne_zero (p := p) (by simpa [hdet] using hA)
    (by simpa [hdet] using hB)
  have hab : b - a ≠ 0 := sub_ne_zero.2 h.symm
  refine ⟨fun x ↦ A + (((x - a) / (b - a) : ℝ) +
    (s * ((x - a) / (b - a) * (1 - (x - a) / (b - a))) : ℝ) * Complex.I : ℂ) • (B - A),
    fun i j ↦ ?_, by simp, by simp [div_self hab], fun x ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h₁ : ContDiff ℝ ∞ fun x ↦ (x - a) / (b - a) := by fun_prop
    have h₂ : ContDiff ℝ ∞ fun x ↦ s * ((x - a) / (b - a) * (1 - (x - a) / (b - a))) := by fun_prop
    exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp h₁).add
      ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)).mul contDiff_const)
  · rw [← hdet]
    exact hs _

end EndpointMatrices
