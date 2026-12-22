module

public import Submersion.Factorization.SafeWindows.Box

/-!
# Uniform safe windows

The two directions of time use the same absolute-continuity argument
on unordered intervals. The entire closed window lies strictly
between the two specified bad points.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.SafeWindows

variable {P Q Z : ℝ → ℝ} {J : Set ℝ} {a b x : ℝ}

theorem Controlled.safe (d : Controlled J P Q Z) (s : uIcc a b ⊆ J)
    (c : Center P Q Z a) (h : |b-a| ≤ 1/100) : Safe P Q Z b := by
  have low : height P Q Z a ≤ 1 := by
    rw [height, max_le_iff, max_le_iff]
    exact ⟨by linarith [c.1], by linarith [c.2.1], by linarith [c.2.2]⟩
  have cont : ContinuousOn (height P Q Z) J :=
    (d.left.continuousOn.const_mul _).sup ((d.right.continuousOn.const_mul _).sup
      (d.radial.continuousOn.abs.div_const _))
  apply d.improve s c h
  intro t ht
  by_contra! high
  have sub : uIcc a t ⊆ J := (uIcc_subset_uIcc_left ht).trans s
  obtain ⟨y, hy, eq, box⟩ := first_hit (cont.mono sub) low high.le
  have hb := uIcc_subset_uIcc_left ht hy
  have le : |y-a| ≤ 1/100 := by
    by_cases e : y = b
    · rwa [e]
    exact (closer hb e).le.trans h
  have small := d.improve ((uIcc_subset_uIcc_left hy).trans sub) c le box
  exact small.strict.ne eq

/-- The safe-window lemma, with either ordering of the bad sets.
It suffices for the closed interval between the bad endpoints to be
contained in the data domain. -/
theorem uniform_safe_windows (d : Controlled J P Q Z) (ab : a < b)
    (s : Icc a b ⊆ J) (o : Opposite P Q Z a b) :
    ∃ t : ℝ, a < t - 1/100 ∧ t + 1/100 < b ∧
      IsCompact (Icc (t - 1/100) (t + 1/100)) ∧
      Icc (t - 1/100) (t + 1/100) ⊆ Ioo a b ∧
      ∀ x ∈ Icc (t - 1/100) (t + 1/100), Safe P Q Z x := by
  obtain ⟨t, ht, good⟩ := d.center ab.le s o
  have each (x) (hx : x ∈ Icc a b) (le : |x-t| ≤ 1/100) : Safe P Q Z x :=
    d.safe ((uIcc_subset_Icc ht hx).trans s) good le
  have left : a < t - 1/100 := by
    by_contra! h
    apply (each a (left_mem_Icc.mpr ab.le) ?_).good o.bad.1
    exact abs_sub_le_iff.mpr ⟨by linarith [ht.1], by linarith⟩
  have right : t + 1/100 < b := by
    by_contra! h
    apply (each b (right_mem_Icc.mpr ab.le) ?_).good o.bad.2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith [ht.2]⟩
  have inc := Icc_subset_Ioo left right
  refine ⟨t, left, right, isCompact_Icc, inc, fun x hx ↦ ?_⟩
  exact each x (Ioo_subset_Icc_self (inc hx))
    (abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)

end Submersion.Factorization.SafeWindows
