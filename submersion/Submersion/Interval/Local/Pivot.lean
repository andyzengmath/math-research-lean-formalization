module

public import Submersion.Interval.Local.Scale
public import Submersion.Interval.Local.Schur

/-!
# Detecting a scalar pivot and bounding its Schur complement

The same input direction and row work throughout a controlled interval.
All constants are independent of the Hilbert space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {d s n : ℕ} {e a K : ℝ}

/-- The lower bound can be chosen before the Hilbert space and the operator. -/
theorem detector (d : ℕ) {c : ℝ} (p : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (A : Rows H d), c ≤ hsNorm A →
      ∃ i w, ‖w‖ ≤ 1 ∧ 2*e ≤ ‖A i w‖ := by
  let η := c / (√(d:ℝ)+1)
  have q : 0 < η := by unfold η; positivity
  have strict : √(d:ℝ) * η < c := by
    have eq : (√(d:ℝ)+1) * η = c := mul_div_cancel₀ _ (by positivity)
    linarith
  refine ⟨η/2, by positivity, ?_⟩
  intro H _ _ A large
  by_contra! bad
  have small : ‖A‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg q.le).mpr fun i ↦
      ContinuousLinearMap.opNorm_le_of_unit_norm q.le ?_
    intro w hw
    linarith [bad i w hw.le]
  exact strict.not_ge (large.trans (Assembly.hs_bound q.le small))

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X : ℝ → Rows H (d+1)} {i : Fin (d+1)} {w : H} {I : Set ℝ}

theorem stable (b : Bound (box 1) s X 1) (hs : 1 ≤ s)
    (hw : ‖w‖ ≤ 1) (det : 2*e ≤ ‖X 0 i w‖) (le : a ≤ min 1 e) :
    ∀ x ∈ box a, e ≤ ‖X x i w‖ := by
  have reg := ((b.coord i).eval hw).lower hs
  intro x hx
  have h := (convex_Ioo (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (reg.smooth t ht).differentiableAt (by simp))
    (C := 1) (fun t ht ↦ by simpa using reg.jets.2 t ht 1 le_rfl)
    (box_mono (le_min_iff.mp le).1 hx)
    (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num)
  have l := (abs_lt.mpr hx).trans_le (le_min_iff.mp le).2
  simp only [one_mul, zero_sub, norm_neg, Real.norm_eq_abs] at h
  have n := norm_sub_norm_le (X 0 i w) (X x i w)
  simp only [Real.norm_eq_abs] at n det ⊢
  linarith

def pivotCost (s : ℕ) (e : ℝ) := 2^s * invCost 1 e s * 1

def schurCost (s : ℕ) (e : ℝ) := 1 + 2^s * 1 * pivotCost s e

theorem pivot_nonneg (s : ℕ) (p : 0 < e) : 0 ≤ pivotCost s e := by
  have h := invCost_nonneg 1 p s
  unfold pivotCost
  positivity

theorem schur_nonneg (s : ℕ) (p : 0 < e) : 0 ≤ schurCost s e := by
  have h := pivot_nonneg s p
  unfold schurCost
  positivity

theorem pivot_bound (b : Bound I s X 1) (hw : ‖w‖ ≤ 1) (p : 0 < e)
    (floor : ∀ x ∈ I, e ≤ ‖X x i w‖) :
    Bound I s (fun x ↦ pivot i w (X x)) (pivotCost s e) :=
  (((b.coord i).eval hw).inv p floor).smul (b.coord i)

theorem schur_bound (b : Bound I s X 1) (hw : ‖w‖ ≤ 1) (p : 0 < e)
    (floor : ∀ x ∈ I, e ≤ ‖X x i w‖) :
    Bound I s (fun x ↦ schur i w (X x)) (schurCost s e) := by
  refine Bound.pi (schur_nonneg s p) fun j ↦ ?_
  have z := b.coord (i.succAbove j)
  exact z.sub ((z.eval hw).smul (pivot_bound b hw p floor))

theorem left_bound (i : Fin (d+1)) (b : Bound I s X 1) (hw : ‖w‖ ≤ 1)
    {D : ℝ → Mat d n} (bd : Bound I s D K) :
    Bound I s (fun x ↦ left i w (X x) (D x)) (max 1 K) := by
  have p : 0 ≤ max 1 K := zero_le_one.trans (le_max_left _ _)
  refine Bound.pi p ?_
  rw [Fin.forall_iff_succAbove i]
  constructor
  · refine Bound.pi p ?_
    rw [Fin.forall_fin_succ]
    simp only [left, Fin.cons_zero, Fin.cons_succ, Fin.insertNth_apply_same, Pi.zero_apply]
    exact ⟨((b.coord i).eval hw).weaken (le_max_left _ _), fun _ ↦ Bound.zero p⟩
  · intro j
    refine Bound.pi p ?_
    rw [Fin.forall_fin_succ]
    simp only [left, Fin.cons_zero, Fin.cons_succ, Fin.insertNth_apply_succAbove]
    exact ⟨((b.coord _).eval hw).weaken (le_max_left _ _),
      fun k ↦ ((bd.coord j).coord k).weaken (le_max_right _ _)⟩

theorem right_bound (b : Bound I s X 1) (hw : ‖w‖ ≤ 1) (p : 0 < e)
    (floor : ∀ x ∈ I, e ≤ ‖X x i w‖) {L : ℝ → Rows H n} (bl : Bound I s L K) :
    Bound I s (fun x ↦ right i w (X x) (L x)) (max (pivotCost s e) K) := by
  refine Bound.pi (bl.jets.1.trans (le_max_right _ _)) ?_
  rw [Fin.forall_fin_succ]
  simp only [right, Fin.cons_zero, Fin.cons_succ]
  exact ⟨(pivot_bound b hw p floor).weaken (le_max_left _ _),
    fun j ↦ (bl.coord j).weaken (le_max_right _ _)⟩

end Submersion.Interval.Local
