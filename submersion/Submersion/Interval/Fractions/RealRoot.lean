module

public import Submersion.Interval.Fractions.RealPivot

/-!
# Linear removal at every genuine real root

The right image determines the projection. Both matrix numerators vanish
before division. One derivative is lost, including for a root at either
endpoint of the original interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational

variable {a : ℝ} {b q r : ℕ}

def OnWindow (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ z ∈ window a, f = fun t ↦ t-z

def Exterior (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ z : ℝ, |z| ≤ a+1 ∧ z ∉ window a ∧ f = fun t ↦ t-z

theorem real_root (ha : 0 < a) : Removal a b q r (OnWindow a) := by
  intro m
  refine ⟨m+1, Nat.le_succ _, ?_⟩
  intro D B pb
  let A := lineCost a (m+1) 1
  let K := max (productCost (m+1) r B A) (productCost (m+1) r A B)
  have pk : 0 ≤ K := by unfold K productCost A lineCost; positivity
  refine ⟨r*(D+2), K, pk, ?_⟩
  rintro _ Z Y W ⟨z, hz, rfl⟩ regZ regY bz by' bw eq
  have l := (abs_le.mpr hz).trans (show a ≤ a+1 by linarith)
  obtain ⟨P, p, idem, zp, py, im⟩ :=
    true_projection (Z z) (Y z) (by simpa using (eq z hz).symm)
  let H := fun t ↦ mix (Z t) (leftLine P z t)
  let G := fun t ↦ mix (rightLine P z t) (Y t)
  have h0 : H z = 0 := by simp [H, leftLine, first, zp]
  have g0 : G z = 0 := by simp [G, rightLine, second, sub_mix, eye_mix, py]
  have h : Entries a (r*(D+2)) H := regZ.mix_of (left_entries _ _)
  have g : Entries a (r*(D+2)) G := by
    rw [add_comm D]
    exact (right_entries P z).mix_of regY
  obtain ⟨bl, bt⟩ := line_bounds ha l p (m+1)
  have boundH : Bound (window a) (m+1) H K := (bz.mix_bound bl).weaken (le_max_left _ _)
  have boundG : Bound (window a) (m+1) G K := (bt.mix_bound by').weaken (le_max_right _ _)
  refine frame_pivot ha (.linear z l) regZ regY bw (left_entries P z) (right_entries P z)
    (cancel_entry ha hz h h0) (cancel_entry ha hz g g0)
    (divided_bound ha hz boundH) (divided_bound ha hz boundG)
    (fun t _ ↦ complementary idem z t) ?_ ?_ eq ?_
  · intro x hx
    simpa only [h0, sub_zero] using identity ha hz boundH hx
  · intro x hx
    simpa only [g0, sub_zero] using identity ha hz boundG hx
  intro x _ e
  obtain rfl := sub_eq_zero.mp e
  simpa [leftLine, rightLine, first, second, add_sub_cancel] using im

end Submersion.Interval.Fractions
