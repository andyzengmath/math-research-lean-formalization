import Hopf.AxisCurvature

/-!
# Localization of the attained minimum

For any initial cutoff a t⁴, the linear variation bound and the exact
comparison plane give a signed window in which every frame at or above
the cutoff stays positive after shearing and cannot realize the minimum.
This result uses no spatial coefficient bound.
-/

namespace Hopf.Ambient

attribute [local irreducible] sec phi curve

/-- An estimate on the exterior branch and the location of every minimizing frame.
The cutoff a can be arbitrarily small and is fixed before the window is chosen. -/
theorem minimum_below_cutoff {a : ℝ} (ha : 0 < a) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ t r : ℝ, 0 < t → t < ε → |r| ≤ c*t^4 →
      Admissible t r ∧
      (∀ x, a*t^4 ≤ 18 * sec t 0 x →
        a*t^4/36 ≤ sec t r (phi r x) ∧ sec t r axisFrame < sec t r (phi r x)) ∧
      (∃ y, ∀ w, sec t r y ≤ sec t r w) ∧
      ∀ y, (∀ w, sec t r y ≤ sec t r w) →
        ∃ x, phi r x = y ∧ 18 * sec t 0 x < a*t^4 := by
  obtain ⟨M, d, hM, hd, hchange⟩ := curvature_taylor
  obtain ⟨δ, hδ, hg⟩ := admissible_box
  let c := min 1 (a/(4*(M+16)))
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨min 1 (min d δ), c, lt_min zero_lt_one (lt_min hd hδ), hc, ?_⟩
  intro t r ht he hr
  obtain ⟨hu, small⟩ := lt_min_iff.mp he
  obtain ⟨hd', hδ'⟩ := lt_min_iff.mp small
  have hrt : |r| ≤ t := by
    have h₁ := mul_le_mul_of_nonneg_right (show c ≤ 1 from min_le_left _ _) (pow_nonneg ht.le 4)
    have h₂ : t^4 ≤ t^1 := pow_le_pow_of_le_one ht.le hu.le (by decide)
    rw [one_mul] at h₁
    rw [pow_one] at h₂
    exact hr.trans (h₁.trans h₂)
  have hr1 := hrt.trans_lt hu
  have htδ : |t| < δ := (abs_of_pos ht).trans_lt hδ'
  have adm := hg t r htδ (hrt.trans_lt hδ')
  have budget : 4*(M+16)*|r| ≤ a*t^4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(M+16))).mp
      (show c ≤ a/(4*(M+16)) from min_le_right _ _)
    calc
      _ ≤ 4*(M+16)*(c*t^4) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = c*(4*(M+16))*t^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have upper : 18 * sec t r axisFrame ≤ 16 * |r| := by
    rw [axis_section (hg t 0 htδ (by rwa [abs_zero]))]
    have sq : r^2 ≤ |r| := by
      rw [← sq_abs]
      exact pow_le_of_le_one (abs_nonneg r) hr1.le (by decide : 2 ≠ 0)
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le hu.le (n := 3)) (sq_nonneg r)
    linarith only [h, sq]
  have high (x : Frame ℝ) (hx : a*t^4 ≤ 18 * sec t 0 x) :
      a*t^4/36 ≤ sec t r (phi r x) ∧ sec t r axisFrame < sec t r (phi r x) := by
    have item := (hchange t r ((abs_of_pos ht).trans_lt hd') (hrt.trans_lt hd') x).1
    rw [curve_eq t x hr1] at item
    have ht4 : 0 < a*t^4 := by positivity
    constructor <;>
      linarith only [(abs_le.mp item).1, budget, abs_nonneg r, upper, hx, ht4]
  refine ⟨adm, high, sec_minimum adm, ?_⟩
  intro y hmin
  obtain ⟨lo, hi⟩ := abs_lt.mp hr1
  obtain ⟨x, rfl⟩ := phi_onto r lo hi y
  exact ⟨x, rfl, lt_of_not_ge fun h ↦ (high x h).2.not_ge (hmin axisFrame)⟩

end Hopf.Ambient
