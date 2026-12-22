module

public import Submersion.Interval.Rational.Coordinates

/-!
# Dimension factors for operator triples, rows and columns

The cost of passing between coordinates and the Hilbert norm depends
only on the two finite output dimensions.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

variable {p d n : ℕ} {b K : ℝ}

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem axis_norm (v : E) : ‖axis E v‖ = ‖v‖ := by
  refine le_antisymm ?_ (WithLp.norm_fst_le E (axis E v))
  rw [axis_apply]
  exact (pair_le v 0).trans_eq (by simp)

theorem Coeff.Controlled.root {T : Coeff E} (h : T.Controlled K) (k : 0 ≤ K)
    (pb : 0 < b) (le : b ≤ 1) (v : Twin E) :
    ‖T.atRoot b v‖ ≤ 4*K*‖v‖ := by
  have base (x : E) (hx : ‖x‖ ≤ ‖v‖) : ‖T.base x‖ ≤ K*‖v‖ :=
    (h.base x).trans (mul_le_mul_of_nonneg_left hx k)
  have slope (x : E) (hx : ‖x‖ ≤ ‖v‖) : ‖(b • T.slope) x‖ ≤ K*‖v‖ := by
    rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg pb.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) le).trans
      ((h.slope x).trans (mul_le_mul_of_nonneg_left hx k))
  have l := WithLp.norm_fst_le E v
  have r := WithLp.norm_snd_le E v
  change ‖coupled T.base (b • T.slope) (pair v.fst v.snd)‖ ≤ _
  rw [coupled_apply]
  refine (pair_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_add_le _ _)).trans ?_)
  linarith only [base _ l, base _ r, slope _ l, slope _ r]

end

theorem Coeff.Controlled.matrix_bound {T : Coeff (Euclid p)}
    (h : T.Controlled K) (k : 0 ≤ K) : T.triple.Bounded K :=
  ⟨entries_norm _ (ContinuousLinearMap.opNorm_le_bound _ k h.base),
    entries_norm _ (ContinuousLinearMap.opNorm_le_bound _ k h.slope),
    entries_norm _ (ContinuousLinearMap.opNorm_le_bound _ k h.rest)⟩

theorem up_norm (v : Fin p → ℝ) : ‖up p v‖ ≤ √(p : ℝ)*‖v‖ := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have e (i : Fin p) : ‖(up p v).ofLp i‖^2 ≤ ‖v‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ ↦ e i)

theorem fst_entry (b : ℝ) (u v : Fin p → ℝ) (i) : ‖u i‖ ≤ ‖liftPair b u v‖ :=
  (PiLp.norm_apply_le (up p u) i).trans (WithLp.norm_fst_le _ (liftPair b u v))

theorem snd_entry (b : ℝ) (u v : Fin p → ℝ) (i) : ‖b • v i‖ ≤ ‖liftPair b u v‖ :=
  (PiLp.norm_apply_le (b • up p v) i).trans (WithLp.norm_snd_le _ (liftPair b u v))

theorem small_columns {A C : Mat d p} (pb : 0 < b) (k : 0 ≤ K)
    (e : ∀ j, ‖evalColumn b A C j‖ ≤ K*b^n) : Small b n K A C := by
  have g : 0 ≤ K*b^n := by positivity
  constructor
  · exact (pi_norm_le_iff_of_nonneg g).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg g).mpr fun j ↦
        (fst_entry b (col A j) (col C j) i).trans (e j)
  · rw [← Real.norm_of_nonneg pb.le, ← norm_smul, Real.norm_of_nonneg pb.le]
    exact (pi_norm_le_iff_of_nonneg g).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg g).mpr fun j ↦
        (snd_entry b (col A j) (col C j) i).trans (e j)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {u v : Rows H p}

theorem small_rows (pb : 0 < b) (k : 0 ≤ K)
    (e : ∀ w, ‖evalRows b u v w‖ ≤ K*b^n*‖w‖) : Small b n K u v := by
  have g : 0 ≤ K*b^n := by positivity
  constructor
  · exact (pi_norm_le_iff_of_nonneg g).mpr fun i ↦
      (u i).opNorm_le_bound g fun w ↦
        (fst_entry b (atVector u w) (atVector v w) i).trans (e w)
  · rw [← Real.norm_of_nonneg pb.le, ← norm_smul, Real.norm_of_nonneg pb.le]
    exact (pi_norm_le_iff_of_nonneg g).mpr fun i ↦
      ((b • v) i).opNorm_le_bound g fun w ↦
        (snd_entry b (atVector u w) (atVector v w) i).trans (e w)

theorem row_norm (u : Rows H p) (w : H) : ‖atVector u w‖ ≤ ‖u‖ * ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    ((u i).le_opNorm w).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm u i) (norm_nonneg _))

theorem Small.rows (s : Small b n K u v) (pb : 0 < b) (w : H) :
    ‖evalRows b u v w‖ ≤ 2*√(p:ℝ)*K*b^n*‖w‖ := by
  have g (r : Rows H p) (le : ‖r‖ ≤ K*b^n) :
      ‖up p (atVector r w)‖ ≤ √(p:ℝ)*(K*b^n*‖w‖) :=
    (up_norm _).trans (mul_le_mul_of_nonneg_left ((row_norm _ _).trans
      (mul_le_mul_of_nonneg_right le (norm_nonneg _))) (Real.sqrt_nonneg _))
  have h : ‖b • v‖ ≤ K*b^n := by rw [norm_smul, Real.norm_of_nonneg pb.le]; exact s.im
  refine (pair_le _ _).trans ?_
  rw [← map_smul, ← at_smul]
  exact (add_le_add (g _ s.re) (g _ h)).trans_eq (by ring)

end Submersion.Interval.Local.Rational
