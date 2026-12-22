module

public import GlobalResolutions.LinearTransport

@[expose] public section

/-!
# The linear term of transport along a subinterval

The derivative of the inverse path is Lipschitz on the closed edge.
The mean value inequality on the interval between the two parameters
bounds the error after subtracting the tangent at the first parameter.
-/

open Set

noncomputable section

namespace GlobalResolutions.Cohesive.TransportOn

private theorem remainder_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ‖f b - (f a + (b - a) • g a)‖ ≤ L * |b - a| ^ 2 := by
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro a b ha hb
  have hsub := uIcc_subset_Icc ha hb
  have hd : ∀ t ∈ uIcc a b,
      HasDerivWithinAt (fun s => f s - (s - a) • g a) (g t - g a) (uIcc a b) t := by
    intro t ht
    have h := ((hasDerivAt_id' t).sub_const a).smul_const (g a)
    rw [one_smul] at h
    exact ((hf t (hsub ht)).mono hsub).fun_sub h.hasDerivWithinAt
  have bound : ∀ t ∈ uIcc a b, ‖g t - g a‖ ≤ L * |b - a| := by
    intro t ht
    refine (hL.norm_sub_le (hsub ht) ha).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) L.coe_nonneg
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => g t - g a) hd bound left_mem_uIcc right_mem_uIcc
  rw [sub_self, zero_smul, sub_zero, sub_right_comm, sub_sub, Real.norm_eq_abs, mul_assoc, ← sq] at h
  exact h

/-- The error in the linear approximation of inverse transport from `a` to `b`
is uniformly quadratic for either order of the two endpoints. -/
theorem interval_bound {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {K U : ℝ → A} (hU : TransportOn (Icc 0 1) K U) (hK : ContDiffOn ℝ 1 K (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ‖U a * Ring.inverse (U b) - (1 + (b - a) • K a)‖ ≤ C * |b - a| ^ 2 := by
  let W (t : ℝ) := Ring.inverse (U t)
  let G (t : ℝ) := W t * K t
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (G t) (Icc 0 1) t :=
    fun _ ht => hU.inverse_deriv ht
  have hG : ContinuousOn G (Icc 0 1) :=
    (HasDerivWithinAt.continuousOn hW).mul hK.continuousOn
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have hW₁ : ContDiffOn ℝ 1 W (Icc 0 1) := (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun t ht => (hW t ht).differentiableWithinAt,
      hG.congr fun t ht => (hW t ht).derivWithin (hu t ht)⟩
  obtain ⟨L, hL, bound⟩ := remainder_bound hW (hW₁.mul hK)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
  have hM₀ := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M * L, mul_nonneg hM₀ hL, ?_⟩
  intro a b ha hb
  have hw : U a * W a = 1 := Ring.mul_inverse_cancel _ (hU.invertible _ ha)
  have hg : U a * G a = K a := Ring.mul_inverse_cancel_left _ _ (hU.invertible _ ha)
  rw [← hw, ← hg, ← mul_smul_comm, ← mul_add, ← mul_sub, mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul (hM a ha) (bound a b ha hb) (norm_nonneg _) hM₀)

end GlobalResolutions.Cohesive.TransportOn
