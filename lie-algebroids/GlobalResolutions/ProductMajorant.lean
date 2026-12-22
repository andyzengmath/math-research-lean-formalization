module

public import GlobalResolutions.NormalSeries
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# A summable derivative bound for ordered pairs

The same Leibniz estimate applies to pairs of groups and to pairs of
individual words. The index sets need no prescribed enumeration.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.NormalSeries

variable {I J E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {P K : Set E} {f : I → E → A} {g : J → E → A}

/-- The two majorants are allowed to vary with derivative order. -/
theorem product_majorant (hP : UniqueDiffOn ℝ P) (hKP : K ⊆ P)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) P) (hg : ∀ j, ContDiffOn ℝ ∞ (g j) P)
    {F : ℕ → I → ℝ} {G : ℕ → J → ℝ}
    (sf : ∀ j, Summable (F j)) (sg : ∀ j, Summable (G j))
    (hF : ∀ j, 0 ≤ F j) (hG : ∀ j, 0 ≤ G j)
    (bf : ∀ j i x, x ∈ K → ‖iteratedFDerivWithin ℝ j (f i) P x‖ ≤ F j i)
    (bg : ∀ j i x, x ∈ K → ‖iteratedFDerivWithin ℝ j (g i) P x‖ ≤ G j i) (m : ℕ) :
    ∃ M : I × J → ℝ, Summable M ∧ 0 ≤ M ∧ ∀ p x, x ∈ K →
      ‖iteratedFDerivWithin ℝ m (fun y => f p.1 y * g p.2 y) P x‖ ≤ M p := by
  let term (j : ℕ) (p : I × J) := (m.choose j : ℝ) * (F j p.1 * G (m - j) p.2)
  refine ⟨fun p => ∑ j ∈ Finset.range (m + 1), term j p, summable_sum ?_, ?_, ?_⟩
  · intro j _
    exact ((sf j).mul_of_nonneg (sg (m - j)) (hF j) (hG (m - j))).mul_left _
  · exact fun p => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hF j p.1) (hG (m - j) p.2))
  · intro p x hx
    refine (norm_iteratedFDerivWithin_mul_le (hf p.1) (hg p.2) hP (hKP hx)
      (by simp)).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (bf j p.1 x hx) (bg (m - j) p.2 x hx) (norm_nonneg _) (hF j p.1))
      (Nat.cast_nonneg _)

/-- A continuous family of derivatives is bounded on the compact set K. -/
theorem norm_derivative_le_sup {u : E → A} (hu : ContDiffOn ℝ ∞ u P) (hP : UniqueDiffOn ℝ P)
    (hKP : K ⊆ P) (hK : IsCompact K) (m : ℕ) (x : E) (hx : x ∈ K) :
    ‖iteratedFDerivWithin ℝ m u P x‖ ≤ ⨆ y : K, ‖iteratedFDerivWithin ℝ m u P y‖ := by
  refine le_ciSup (f := fun y : K => ‖iteratedFDerivWithin ℝ m u P y‖) ?_ ⟨x, hx⟩
  have hc := hu.continuousOn_iteratedFDerivWithin (m := m) (by simp) hP
  refine (hK.bddAbove_image (hc.norm.mono hKP)).mono ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨y, y.property, rfl⟩

end GlobalResolutions.NormalSeries
