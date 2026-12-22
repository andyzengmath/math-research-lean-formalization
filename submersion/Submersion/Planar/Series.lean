module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth sums with disjoint nonzero sets

A single weight works for both entries of each row or column. The bump on the whole
domain makes each summand compactly supported without affecting the germ at zero.
-/

@[expose] public section

noncomputable section

open Filter Topology Function Set
open scoped ContDiff NNReal

namespace Submersion.Planar

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scale a compactly supported smooth map to control all derivatives through a finite order. -/
private theorem scale (f : E → Plane) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (r • f) x‖ ≤ ε := by
  have bound (i : ℕ) : ∃ b, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ b := by
    have h := (hf.continuous_iteratedFDeriv (m := i) (by simp)).norm
    obtain ⟨b, hb⟩ := h.bddAbove_range_of_hasCompactSupport
      ((hc.iteratedFDeriv (𝕜 := ℝ) i).comp_left (g := norm) norm_zero)
    exact ⟨b, fun x ↦ hb (mem_range_self _)⟩
  choose b hb using bound
  let M := max (((Finset.range (n + 1)).image b).max' (by simp)) 1
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / M, div_pos hε hm, fun i hi x ↦ ?_⟩
  have hle : b i ≤ M := le_trans (Finset.le_max' _ _
    (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.mpr hi))) (le_max_left _ _)
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (div_pos hε hm).le]
  exact (mul_le_mul_of_nonneg_left ((hb i x).trans hle) (div_pos hε hm).le).trans_eq
    (div_mul_cancel₀ _ hm.ne')

/-- At a point where only the `n`th term can contribute, the assembled value is explicit. -/
theorem assemble [FiniteDimensional ℝ E] (f : ℕ → E → Plane) (hf : ∀ n, ContDiff ℝ ∞ (f n)) :
    ∃ (g : E → Plane) (r : ℕ → ℝ) (χ : E → ℝ), ContDiff ℝ ∞ g ∧
      (∀ n, 0 < r n) ∧ (∀ᶠ x in 𝓝 0, χ x = 1) ∧
      ∀ x n, (∀ i, i ≠ n → f i x = 0) → g x = r n • χ x • f n x := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let F : ℕ → E → Plane := fun n x ↦ χ x • f n x
  have smooth (n : ℕ) : ContDiff ℝ ∞ (F n) := χ.contDiff.smul (hf n)
  have compact (n : ℕ) : HasCompactSupport (F n) := χ.hasCompactSupport.smul_right
  obtain ⟨δ, hδ, c, hsum, _⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  choose r hr norm_le using fun n ↦ scale (F n) (smooth n) (compact n) n (δ n)
    (show (0 : ℝ) < δ n from hδ n)
  refine ⟨fun x ↦ ∑' n, (r n • F n) x, r, χ, ?_, hr, χ.eventuallyEq_one, ?_⟩
  · refine contDiff_tsum_of_eventually (fun n ↦ (smooth n).const_smul (r n))
      (fun _ _ ↦ (NNReal.hasSum_coe.mpr hsum).summable) ?_
    intro i _
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.mpr ⟨i, fun n hn x ↦ norm_le n i hn x⟩
  · intro x n h
    change (∑' i, (r i • F i) x) = (r n • F n) x
    exact tsum_eq_single n fun i hi ↦ by simp [F, h i hi]

end Submersion.Planar
