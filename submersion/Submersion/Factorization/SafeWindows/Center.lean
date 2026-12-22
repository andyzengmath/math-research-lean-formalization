module

public import Submersion.Factorization.SafeWindows.Band

/-!
# Reaching the small box between opposite bad endpoints
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.SafeWindows

variable {J : Set ℝ} {P Q Z : ℝ → ℝ} {a b x : ℝ}

def Center (P Q Z : ℝ → ℝ) (x : ℝ) :=
  P x ≤ 1/100 ∧ Q x ≤ 1/100 ∧ |Z x| ≤ 4

theorem stop (c : ContinuousOn Z (uIcc a b)) (ha : 4 ≤ Z a) :
    ∃ t ∈ uIcc a b, (∀ x ∈ uIcc a t, 4 ≤ Z x) ∧ (Z t = 4 ∨ t = b) := by
  by_cases h : ∀ x ∈ uIcc a b, 4 ≤ Z x
  · exact ⟨b, right_mem_uIcc, h, Or.inr rfl⟩
  push Not at h
  obtain ⟨x, hx, lt⟩ := h
  have sub := uIcc_subset_uIcc_left hx
  obtain ⟨t, ht, eq, up⟩ := first_hit (c.mono sub).neg (r := -4)
    (by simpa using ha) (by simpa using lt.le)
  exact ⟨t, sub ht, fun y hy ↦ by simpa using up y hy, Or.inl (by simpa using eq)⟩

theorem low_cost (p : 0 ≤ P x) (h : cost P Z x ≤ 1/10000) :
    P x ≤ 1/100 ∧ |Z x| * P x ≤ 1/10000 := by
  unfold cost at h
  exact ⟨le_of_sq_le_sq (by linarith [mul_nonneg (abs_nonneg (Z x)) p]) (by norm_num),
    by linarith [sq_nonneg (P x)]⟩

theorem landing (p : 0 ≤ P x) (q : 0 ≤ Q x) (z : 4 ≤ |Z x|)
    (w : |joint P Q Z x| ≤ 1/25) :
    P x ≤ 1/100 ∧ Q x ≤ 1/100 ∧ ¬ Bad P Q Z x := by
  obtain ⟨u,v⟩ := small_sum p q z w
  refine ⟨u,v, ?_⟩
  rw [joint, abs_mul, abs_of_nonneg (add_nonneg p q), mul_add] at w
  rintro (bad | bad)
  · unfold cost at bad
    linarith [pow_le_pow_left₀ p u 2, mul_nonneg (abs_nonneg (Z x)) q]
  unfold cost at bad
  linarith [pow_le_pow_left₀ q v 2, mul_nonneg (abs_nonneg (Z x)) p]

theorem Controlled.down (d : Controlled J P Q Z) (ab : a ≤ b) (s : Icc a b ⊆ J)
    (z : 4 ≤ Z a) (w : |joint P Q Z a| ≤ 1/100) (bad : Bad P Q Z b) :
    ∃ t ∈ Icc a b, Center P Q Z t := by
  have sub : uIcc a b ⊆ J := by rwa [uIcc_of_le ab]
  obtain ⟨t, ht, high, endpt⟩ := stop (d.radial.continuousOn.mono sub) z
  rw [uIcc_of_le ab] at ht
  rw [uIcc_of_le ht.1] at high
  have p := high t (right_mem_Icc.mpr ht.1)
  have bound := d.forward ht.1 ((Icc_subset_Icc le_rfl ht.2).trans s) high w
  obtain ⟨u,v,ne⟩ := landing (d.p _ (s ht)) (d.q _ (s ht)) (p.trans (le_abs_self _)) bound
  have e := endpt.resolve_right (fun he ↦ ne (he.symm ▸ bad))
  exact ⟨t, ht, u, v, by rw [e]; norm_num⟩

theorem Controlled.up (d : Controlled J P Q Z) (ab : a ≤ b) (s : Icc a b ⊆ J)
    (z : Z b ≤ -4) (w : |joint P Q Z b| ≤ 1/100) (bad : Bad P Q Z a) :
    ∃ t ∈ Icc a b, Center P Q Z t := by
  have sub : uIcc b a ⊆ J := by rwa [uIcc_of_ge ab]
  obtain ⟨t, ht, high, endpt⟩ := stop (d.radial.continuousOn.mono sub).neg
    (by change 4 ≤ -Z b; linarith)
  rw [uIcc_of_ge ab] at ht
  rw [uIcc_of_ge ht.2] at high
  have neg (x) (hx : x ∈ Icc t b) : Z x ≤ -4 := by
    have h : 4 ≤ -Z x := high x hx
    linarith
  have p := neg t (left_mem_Icc.mpr ht.2)
  have bound := d.backward ht.2 ((Icc_subset_Icc ht.1 le_rfl).trans s) neg w
  obtain ⟨u,v,ne⟩ := landing (d.p _ (s ht)) (d.q _ (s ht))
    (by linarith [neg_le_abs (Z t)]) bound
  have e := endpt.resolve_right (fun he ↦ ne (he.symm ▸ bad))
  change -Z t = 4 at e
  exact ⟨t, ht, u, v, by rw [abs_of_nonpos (by linarith : Z t ≤ 0), e]⟩

theorem Controlled.center (d : Controlled J P Q Z) (ab : a ≤ b) (s : Icc a b ⊆ J)
    (o : Opposite P Q Z a b) : ∃ t ∈ Icc a b, Center P Q Z t := by
  obtain ⟨x, hx, l, r⟩ := d.meeting ab s o
  have p := d.p _ (s hx)
  have q := d.q _ (s hx)
  obtain ⟨u,hp⟩ := low_cost p l
  obtain ⟨v,hq⟩ := low_cost q r
  have w : |joint P Q Z x| ≤ 1/100 := by
    rw [joint, abs_mul, abs_of_nonneg (add_nonneg p q), mul_add]
    linarith
  by_cases mid : |Z x| ≤ 4
  · exact ⟨x, hx, u, v, mid⟩
  rw [abs_le] at mid
  rcases not_and_or.mp mid with n | h
  · have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    obtain ⟨t, ht, g⟩ := d.up hx.1 (sub.trans s) (not_le.mp n).le w o.bad.1
    exact ⟨t, sub ht, g⟩
  have sub : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  obtain ⟨t, ht, g⟩ := d.down hx.2 (sub.trans s) (not_le.mp h).le w o.bad.2
  exact ⟨t, sub ht, g⟩

end Submersion.Factorization.SafeWindows
