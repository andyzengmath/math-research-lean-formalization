module

public import Submersion.Factorization.Compression.Slope

/-!
# A C¹ signed norm on an arbitrary open subset of the line

At a simultaneous zero of the curve and its derivative the derivative
bound gives continuity, even along an accumulation of other zeros.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : ℝ → H} {I : Set ℝ}

structure SignedNorm (I : Set ℝ) (v : ℝ → H) (h : ℝ → ℝ) : Prop where
  regular : ContDiffOn ℝ 1 h I
  size : ∀ t ∈ I, |h t| = ‖v t‖
  bound : ∀ t ∈ I, |deriv h t| ≤ ‖deriv v t‖

theorem signed_norm (o : IsOpen I) (s : ContDiffOn ℝ 1 v I) : ∃ h, SignedNorm I v h := by
  have op := active_open o s
  obtain ⟨u,b⟩ := orient op (fun _ ht ↦ local_direction o s ht)
  let h (t : ℝ) := ⟪u t, v t⟫_ℝ
  have align (t) (ht : t ∈ active v I) : ‖u t‖ = 1 ∧ v t = h t • u t := by
    obtain ⟨_,unit,r,_,eq⟩ := b t ht
    refine ⟨unit, ?_⟩
    by_cases z : v t = 0
    · simp [h,z]
    have e : v t = r • u t := by simpa [line,z] using eq
    unfold h
    rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, unit, one_pow, mul_one]
  have size (t) (ht : t ∈ I) : |h t| = ‖v t‖ := by
    by_cases z : v t = 0
    · simp [h,z]
    obtain ⟨a,e⟩ := align t ⟨ht,Or.inl z⟩
    rw [e, norm_smul, a, mul_one, Real.norm_eq_abs]
  have dv (t) (ht : t ∈ I) :=
    ((s.differentiableOn one_ne_zero).differentiableAt (o.mem_nhds ht)).hasDerivAt
  have dh (t) (ht : t ∈ I) : HasDerivAt h ⟪u t,deriv v t⟫_ℝ t := by
    by_cases ok : t ∈ active v I
    · exact signed_slope (dv t ht) (b _ ok).1 ((op.eventually_mem ok).mono align)
    have z : v t = 0 := by_contra fun ne ↦ ok ⟨ht,Or.inl ne⟩
    have f : deriv v t = 0 := by_contra fun ne ↦ ok ⟨ht,Or.inr ne⟩
    rw [f, inner_zero_right]
    exact flat_slope ((dv t ht).congr_deriv f) z ((o.eventually_mem ht).mono size)
  have bound (t) (ht : t ∈ I) : |deriv h t| ≤ ‖deriv v t‖ := by
    rw [(dh t ht).deriv]
    by_cases z : deriv v t = 0
    · simp [z]
    have e := (b t ⟨ht,Or.inr z⟩).2.1
    exact (abs_real_inner_le_norm _ _).trans (by rw [e, one_mul])
  have cont (t) (ht : t ∈ I) : ContinuousAt (deriv h) t := by
    have cv := (s.deriv_of_isOpen o (show (0 : WithTop ℕ∞) + 1 ≤ 1 by simp)
      ).continuousOn.continuousAt (o.mem_nhds ht)
    by_cases z : deriv v t = 0
    · have zero : deriv h t = 0 := by simpa [z] using bound t ht
      rw [ContinuousAt, zero, tendsto_zero_iff_norm_tendsto_zero]
      have near := cv.norm.tendsto
      rw [z, norm_zero] at near
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((o.eventually_mem ht).mono fun y hy ↦ by rw [Real.norm_eq_abs]; exact bound y hy) near
    apply ((b t ⟨ht, Or.inr z⟩).1.inner (𝕜 := ℝ) cv).congr
    filter_upwards [o.eventually_mem ht] with y hy
    exact (dh _ hy).deriv.symm
  refine ⟨h, ?_, size, bound⟩
  rw [← zero_add 1, contDiffOn_succ_iff_deriv_of_isOpen o, contDiffOn_zero]
  exact ⟨fun t ht ↦ (dh t ht).differentiableAt.differentiableWithinAt, by simp,
    fun t ht ↦ (cont t ht).continuousWithinAt⟩

end Submersion.Factorization.Compression
