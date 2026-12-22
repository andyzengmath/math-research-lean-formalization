module

public import Submersion.Interval.Fractions.LinearExpansion
public import Submersion.Interval.Rational.Separation

/-!
# Real spectral separation at a prescribed threshold

A small product of two rectangular matrices gives one real projection.
The left error is paid for by the small spectral modes. For the right
error the large modes allow division by the threshold.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational

variable {b q r : ℕ} {δ B : ℝ}

theorem column_mul (A : Mat b r) (Y : Mat r q) (j : Fin q) :
    col (mix A Y) j = mix A (col Y j) := by
  funext i
  simp only [mix, col, Finset.sum_apply, Pi.smul_apply]

theorem norm_column (A : Mat b q) (j : Fin q) : ‖col A j‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦
    (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

theorem by_columns (A : Mat b q) (p : 0 ≤ B) (h : ∀ j, ‖up b (col A j)‖ ≤ B) :
    ‖A‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg p).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg p).mpr fun j ↦
      (PiLp.norm_apply_le (up b (col A j)) i).trans (h j)

theorem cut_bound (A : Mat b r) (δ : ℝ) :
    ‖matrix (Separate.proj (realize A) δ)‖ ≤ dim r := by
  let h := Separate.symmetric (realize A)
  let T := Separate.proj (realize A) δ
  apply entries_norm
  apply ContinuousLinearMap.opNorm_le_bound _ (dim_nonneg _)
  intro v
  have g : ‖T v‖ ≤ dim r * 1 * ‖v‖ := by
    apply Modes.norm_on h T
    intro w x unit eq
    rw [show T = Modes.cut h (δ^2) from rfl, Modes.cut_act h _ eq]
    split <;> simp [unit]
  rw [mul_one] at g
  exact g

theorem cut_matrix (A : Mat b r) (Y : Mat r q) (p : 0 < δ) (pb : 0 ≤ B)
    (e : ‖mix A Y‖ ≤ B * δ^2) :
    ∃ P : Mat r r, ‖P‖ ≤ dim r ∧ mix P P = P ∧ ‖mix A P‖ ≤ dim r * δ ∧
      ‖mix (eye r-P) Y‖ ≤ dim r * (√(b:ℝ)*B) * δ := by
  let T := Separate.proj (realize A) δ
  have d := dim_nonneg r
  refine ⟨matrix T, cut_bound A δ, ?_, ?_, ?_⟩
  · apply matrix_ext
    intro v
    apply up_inj
    rw [mix_assoc, up_matrix, up_matrix]
    exact Modes.cut_idem (Separate.symmetric _) _ _
  · apply by_columns _ (mul_nonneg d p.le)
    intro j
    rw [column_mul, ← realize_up]
    let v := EuclideanSpace.basisFun (Fin r) ℝ j
    have h : up r (col (matrix T) j) = T v := rfl
    rw [h]
    have unit : ‖v‖ = 1 := (EuclideanSpace.basisFun _ _).orthonormal.norm_eq_one j
    exact (Separate.small (realize A) p v).trans_eq (by rw [unit, mul_one]; rfl)
  apply by_columns _ (by positivity)
  intro j
  rw [column_mul, sub_mix, eye_mix, map_sub, up_matrix]
  have u : ‖up b (col (mix A Y) j)‖ ≤ √(b:ℝ) * (B * δ^2) :=
    (up_norm _).trans (mul_le_mul_of_nonneg_left ((norm_column _ _).trans e)
      (Real.sqrt_nonneg _))
  rw [column_mul, ← realize_up] at u
  apply (mul_le_mul_iff_of_pos_left p).mp
  exact (Separate.large (realize A) p (up r (col Y j))).trans
    ((mul_le_mul_of_nonneg_left u d).trans_eq (by ring))

end Submersion.Interval.Fractions
