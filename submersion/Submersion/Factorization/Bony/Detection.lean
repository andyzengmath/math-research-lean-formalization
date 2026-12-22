module

public import Submersion.Factorization.Interpolation
public import Submersion.Interval.Local.Prepared

/-!
# A positive value near a detected jet

The step in the finite difference depends only on the prescribed
interval and the lower bound on the previous derivative.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval.Local

variable {D : ℕ} {c δ : ℝ}

theorem signal (p : 0 < c) (d : δ ∈ Ioo (0:ℝ) 1) (D : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ g : ℝ → ℝ, Bound (box 1) (D+1) g 1 →
      (∃ i ≤ D, c ≤ ‖iteratedDeriv i g 0‖) → ∃ t ∈ box δ, b ≤ ‖g t‖ := by
  induction D generalizing δ
  all_goals
    have dp := d.1
    have center : 0 ∈ box δ := ⟨neg_lt_zero.mpr dp, dp⟩
  case zero =>
    refine ⟨c, p, ?_⟩
    rintro g _ ⟨i, le, h⟩
    exact ⟨0, center, by simpa [show i = 0 by omega] using h⟩
  case succ D ih =>
    obtain ⟨b, pb, use⟩ := ih (show δ/2 ∈ Ioo (0:ℝ) 1 from
      ⟨by positivity, by linarith [d.2]⟩)
    let r := min (δ/2) (b/2)
    have pr : 0 < r := by unfold r; positivity
    refine ⟨min c (r*b/4), by positivity, ?_⟩
    rintro g h ⟨i, le, big⟩
    cases i with
    | zero =>
      exact ⟨0, center, (min_le_left _ _).trans (by simpa using big)⟩
    | succ i =>
      rw [iteratedDeriv_succ'] at big
      obtain ⟨t, ht, e⟩ := use (deriv g) h.deriv_bound ⟨i, by omega, big⟩
      have l : t ∈ box δ := box_mono (by linarith) ht
      have a : t+r ∈ box δ := by
        have u : r ≤ δ/2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2]
      have sub : uIcc (t+r) t ⊆ box 1 :=
        (ordConnected_Ioo.uIcc_subset a l).trans (box_mono d.2.le)
      have diff (x) (hx : x ∈ uIcc (t+r) t) := h.smooth x (sub hx)
      have v := velocity_bound zero_le_one
        (fun x hx ↦ (diff x hx).differentiableAt (by simp))
        (fun x hx ↦ (h.deriv_bound.smooth x (sub hx)).differentiableAt (by simp))
        (fun x hx ↦ by
          simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using
            h.jets.2 x (sub hx) 2 (by omega))
      rw [add_sub_cancel_left, Real.norm_of_nonneg pr.le] at v
      by_contra! small
      have low (x) (hx : x ∈ box δ) := (small x hx).trans_le (min_le_right _ _)
      have cap : r ≤ b/2 := min_le_right _ _
      linarith only [v, low t l, low (t+r) a, mul_le_mul_of_nonneg_left e pr.le,
        mul_le_mul_of_nonneg_left cap pr.le]

end Submersion.Factorization.Bony
