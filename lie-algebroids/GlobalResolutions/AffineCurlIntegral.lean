module

public import GlobalResolutions.AffineFlatCorrection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Curl of a one-form given by a parameter integral

Differentiate a vector-valued integral, evaluate it on two fixed directions,
and use the fundamental theorem of calculus for their antisymmetric part.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem eval_integral {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → H →L[ℝ] F}
    (h : ContinuousOn φ (Icc 0 1)) (u : H) :
    (∫ t in Ioc (0 : ℝ) 1, φ t) u = ∫ t in Ioc (0 : ℝ) 1, φ t u := by
  exact ContinuousLinearMap.integral_apply
    (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self) u

/-- The endpoint formula only requires the antisymmetric derivative identity
on the given segment. -/
theorem curl_integral {W : Set V} {x : V} (hW : IsOpen W) (hx : x ∈ W)
    {F : V → ℝ → V →L[ℝ] ℝ} (hF : ContDiffOn ℝ 1 F.uncurry (W ×ˢ Icc 0 1))
    {G : ℝ → ℝ} (v w : V)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G
      (fderiv ℝ (fun y => F y t) x v w - fderiv ℝ (fun y => F y t) x w v) t) :
    let u := fun y => ∫ t in (0 : ℝ)..1, F y t
    fderiv ℝ u x v w - fderiv ℝ u x w v = G 1 - G 0 := by
  let D := fun t => fderiv ℝ (fun y => F y t) x
  have joint : ContinuousOn (fun p : V × ℝ => fderiv ℝ (fun y => F y p.2) p.1)
      (W ×ˢ Icc 0 1) := (hF.fderiv_left hW (n := 0)).continuousOn
  have hD : ContinuousOn D (Icc (0 : ℝ) 1) :=
    joint.comp (f := fun t => (x, t)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hx, ht⟩)
  have int (u : V) (z : V) : IntervalIntegrable (fun t => D t u z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hD.clm_apply continuousOn_const).clm_apply continuousOn_const
  have eval (u z : V) :
      fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, F y t) x u z = ∫ t in (0 : ℝ)..1, D t u z := by
    have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F)
      (hW.mem_nhds hx) isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hF
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [hd.fderiv]
    exact (congrArg (fun a : V →L[ℝ] ℝ => a z) (eval_integral hD u)).trans
      (eval_integral (hD.clm_apply (continuousOn_const (c := u))) z)
  have step : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G (D t v w - D t w v) t := by
    rw [uIcc_of_le zero_le_one]
    exact hG
  dsimp only
  rw [eval v w, eval w v, ← intervalIntegral.integral_sub (int v w) (int w v)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt step ((int v w).sub (int w v))

end GlobalResolutions.Affine