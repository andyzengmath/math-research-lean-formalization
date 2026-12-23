import Hopf.ProfileLaw
import Hopf.SurfaceLaw

/-! # Sheared curvature coefficients at the minimizing normal section -/

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation Reduction Slope

private theorem profile_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ z : Axes, normalProfile z.val ≤ B * tiltSq z.val := by
  have hP : Continuous (Profile.P : ℝ → ℝ) := by
    unfold Profile.P
    fun_prop
  have hden : Continuous (fun c : ℝ ↦ 216 * (6 - c)) := by fun_prop
  have continuous : ContinuousOn (Profile.j : ℝ → ℝ) (Set.Icc (-1) 1) :=
    hP.continuousOn.div hden.continuousOn fun c hc ↦ by
      change (216 : ℝ) * (6 - c) ≠ 0
      linarith only [hc.2]
  obtain ⟨B, bound⟩ := isCompact_Icc.bddAbove_image continuous
  have upper {c : ℝ} (hc : c ∈ Set.Icc (-1) 1) : Profile.j c ≤ max B 1 :=
    (bound (Set.mem_image_of_mem _ hc)).trans (le_max_left _ _)
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro z
  obtain ⟨lo, hi⟩ := abs_le.mp (cosine_le z.property)
  rw [mul_comm (max B 1), tiltSq, add_mul, normalProfile]
  exact add_le_add (mul_le_mul_of_nonneg_left (upper ⟨lo, hi⟩) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (upper ⟨by linarith, by linarith⟩) (sq_nonneg _))

private theorem abs_of_weighted_square {M K u v c₁ c₂ y : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : c₁ ≤ (1+K)^2) (h₂ : c₂ ≤ (1+K)^2)
    (h : y^2 ≤ M*(c₁*u^2 + c₂*v^2)) : |y| ≤ ((1+M)*(1+K))*(u+v) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    y^2 ≤ M*(c₁*u^2 + c₂*v^2) := h
    _ ≤ M*((1+K)^2*u^2 + (1+K)^2*v^2) := by gcongr
    _ ≤ M*((1+K)^2*(u+v)^2) := by
      rw [← mul_add]
      gcongr
      nlinarith only [mul_nonneg hu hv]
    _ ≤ (1+M)^2*((1+K)^2*(u+v)^2) := by
      gcongr
      nlinarith only [sq_nonneg M, hM]
    _ = (((1+M)*(1+K))*(u+v))^2 := by ring

private theorem scaled_center {M K t d b l i : ℝ} (hM : 0 < M) (hK : 0 ≤ K)
    (ht : 0 < t) (hd : 0 ≤ d) (h : Scaled M t b l i) (hb : b ≤ K*t^4*d^2) :
    |l| ≤ ((1+M)*(1+K))*(t^4*d + d^2) ∧
      |i - 16*t^3| ≤ ((1+M)*(1+K))*(t^4 + d) := by
  have h0 := h.nonneg hM ht
  constructor
  · apply abs_of_weighted_square hM.le hK (by positivity) (sq_nonneg d)
      (c₁ := 2*K) (c₂ := K^2) (by nlinarith only [sq_nonneg K])
      (by nlinarith only [hK])
    apply (mul_le_mul_iff_right₀ (pow_pos ht 8)).mp
    calc
      t^8*l^2 ≤ M*b*(2*t^12+b) := h.1
      _ ≤ M*(K*t^4*d^2)*(2*t^12 + K*t^4*d^2) := by gcongr
      _ = _ := by ring
  · apply abs_of_weighted_square hM.le hK (by positivity) hd (c₁ := 1) (c₂ := K)
      (by nlinarith only [sq_nonneg K, hK]) (by nlinarith only [sq_nonneg K, hK])
    apply (mul_le_mul_iff_right₀ (pow_pos ht 4)).mp
    calc
      t^4*(i-16*t^3)^2 ≤ M*(t^12+b) := h.2
      _ ≤ M*(t^12 + K*t^4*d^2) := by gcongr
      _ = _ := by ring

/-- Both coefficient estimates on the actual minimizing section, over all axes. -/
theorem center_control {b r δ C : ℝ} {hb : Reduction.Window directions b}
    {s : Reduction.Motion} (law : ProfileLaw hb r δ C s) :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ t, 0 < t → t < ε → ∀ z : Axes,
      let x := normalFrame hb (z,s z t)
      let d := Real.sqrt (tiltSq z.val)
      |firstCoeff t x| ≤ A*(t^4*d + d^2) ∧
      |secondCoeff t x - 16*t^3| ≤ A*(t^4 + d) := by
  obtain ⟨M, a, hM, ha, scaled⟩ := scaled_control_of_rotation_jets Surface.rotation_identities
  obtain ⟨B, hB, upper⟩ := profile_upper
  let K := 9*(B+C)
  have hC := law.constant
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(1+M)*(1+K), min a (min δ 1), by positivity, lt_min ha (lt_min law.time one_pos), ?_⟩
  intro t ht he z
  obtain ⟨hta, htδ, ht₁⟩ := (lt_min_iff.mp he).imp_right lt_min_iff.mp
  let x := normalFrame hb (z,s z t)
  apply scaled_center hM hK.le ht (Real.sqrt_nonneg _) (scaled t ht hta x)
  rw [Real.sq_sqrt (tilt_nonneg _)]
  have e := (abs_le.mp (law.expansion ((abs_of_pos ht).trans_le htδ.le) z)).2
  rw [project, family_section, abs_of_pos ht] at e
  have p := mul_le_mul_of_nonneg_left (upper z) (pow_nonneg ht.le 4)
  have q : C*t^5*tiltSq z.val ≤ C*t^4*tiltSq z.val :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le ht₁.le (by decide : 4 ≤ 5)) hC.le) (tilt_nonneg _)
  dsimp only [x, K]
  nlinarith only [e, p, q]

end Hopf.Ambient.Article
