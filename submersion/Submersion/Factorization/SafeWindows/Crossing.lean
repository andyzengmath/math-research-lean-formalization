module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.Linarith

/-!
# A crossing lemma for absolutely continuous functions

On a band where the derivative is nonpositive almost everywhere a
continuous trajectory cannot traverse the band upwards. Only the
part of the interval between two level hits is integrated.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Factorization.SafeWindows

variable {a b l r : ℝ} {f : ℝ → ℝ}

theorem closer {u v : ℝ} (h : u ∈ uIcc a v) (ne : u ≠ v) : |u-a| < |v-a| := by
  rcases mem_uIcc.mp h with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    exact sub_lt_sub_right (h.2.lt_of_ne ne) _
  rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
  exact neg_lt_neg (sub_lt_sub_right (h.1.lt_of_ne ne.symm) _)

theorem first_hit (c : ContinuousOn f (uIcc a b)) (ha : f a ≤ r) (hb : r ≤ f b) :
    ∃ y ∈ uIcc a b, f y = r ∧ ∀ t ∈ uIcc a y, f t ≤ r := by
  let S := uIcc a b ∩ f ⁻¹' {r}
  have k : IsCompact S := isCompact_uIcc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_uIcc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, eq⟩ := intermediate_value_uIcc c (mem_uIcc.mpr (Or.inl ⟨ha,hb⟩))
  obtain ⟨y, hy, m⟩ := k.exists_isMinOn ⟨t,ht,eq⟩
    (show ContinuousOn (fun x ↦ |x-a|) S by fun_prop)
  have e : f y = r := hy.2
  refine ⟨y, hy.1, e, fun u hu ↦ ?_⟩
  by_contra! lt
  have ne : u ≠ y := fun h ↦ lt.ne (h ▸ e.symm)
  have sub : uIcc a u ⊆ uIcc a b :=
    (uIcc_subset_uIcc_left hu).trans (uIcc_subset_uIcc_left hy.1)
  obtain ⟨w, hw, ew⟩ := intermediate_value_uIcc (c.mono sub)
    (mem_uIcc.mpr (Or.inl ⟨ha,lt.le⟩))
  have low : |y-a| ≤ |w-a| := m ⟨sub hw, ew⟩
  have le : |w-a| ≤ |u-a| := by
    by_cases h : w = u
    · rw [h]
    exact (closer hw h).le
  exact (closer hu ne).not_ge (low.trans le)

theorem decrease (ac : AbsolutelyContinuousOnInterval f a b) (ab : a ≤ b)
    (d : ∀ᵐ t, t ∈ Icc a b → deriv f t ≤ 0) : f b ≤ f a := by
  have h := intervalIntegral.integral_mono_ae_restrict (μ := volume) ab
    ac.intervalIntegrable_deriv (intervalIntegrable_const (c := (0:ℝ)))
    ((ae_restrict_iff' measurableSet_Icc).mpr d)
  rw [ac.integral_deriv_eq_sub] at h
  simpa using h

theorem blocked (ac : AbsolutelyContinuousOnInterval f a b) (ab : a ≤ b)
    (lt : l < r) (ha : f a ≤ l) (hb : r ≤ f b)
    (d : ∀ᵐ t, t ∈ Icc a b → f t ∈ Icc l r → deriv f t ≤ 0) : False := by
  obtain ⟨v, hv, ev, top⟩ := first_hit ac.continuousOn (ha.trans lt.le) hb
  rw [uIcc_of_le ab] at hv
  have sub : uIcc v a ⊆ uIcc a b := by
    rw [uIcc_comm]
    exact uIcc_subset_uIcc_left (by rwa [uIcc_of_le ab])
  obtain ⟨u, hu, eu, bot⟩ := first_hit (ac.continuousOn.mono sub).neg
    (r := -l) (by simpa [ev] using lt.le) (by simpa using ha)
  rw [uIcc_comm, uIcc_of_le hv.1] at hu
  rw [uIcc_comm, uIcc_of_le hu.2] at bot
  rw [uIcc_of_le hv.1] at top
  have seg : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have s : uIcc u v ⊆ uIcc a b := by rwa [uIcc_of_le hu.2, uIcc_of_le ab]
  have dec : f v ≤ f u := by
    apply decrease (ac.mono s) hu.2
    filter_upwards [d] with t dt ht
    exact dt (seg ht) ⟨by simpa using bot t ht, top t ⟨hu.1.trans ht.1,ht.2⟩⟩
  change -f u = -l at eu
  linarith

end Submersion.Factorization.SafeWindows
