module

public import GlobalResolutions.AffineTwoDerivative

@[expose] public section

/-!
# Relative Poincaré identity for a closed two-form

Take an ambient extension of the coefficients along a convex set. Its
exterior derivative is only used at points of the original set, where
unique differentiability identifies it with the given relative derivative.
-/

open Set ContinuousAlternatingMap MeasureTheory
open scoped ContDiff
open GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : TwoForm V} {U S : Set V} {o x : V}

private theorem density_smooth (hβ : ContDiffOn ℝ ∞ β U) {W : Set V}
    (hin : ∀ y ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, o + t • (y - o) ∈ U) :
    ContDiffOn ℝ ∞ (twoDensity o β).uncurry (W ×ˢ Icc 0 1) := by
  let path := fun p : V × ℝ => o + p.2 • (p.1 - o)
  have hp : ContDiff ℝ ∞ path := by unfold path; fun_prop
  have maps : MapsTo path (W ×ˢ Icc 0 1) U := fun _ h => hin _ h.1 _ h.2
  have hc := twoSlots_contDiff.comp_contDiffOn (hβ.comp hp.contDiffOn maps)
  have hv := hc.clm_apply (contDiffOn_fst.sub (contDiffOn_const (c := o)))
  exact contDiffOn_snd.smul hv

private theorem radialTwo_ambient (hU : IsOpen U) (hβ : ContDiffOn ℝ ∞ β U)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, o + t • (x - o) ∈ U)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, extDeriv β (o + t • (x - o)) = 0) :
    DifferentiableAt ℝ (radialTwo o β) x ∧
    ∀ v w, fderiv ℝ (radialTwo o β) x v w - fderiv ℝ (radialTwo o β) x w v = β x ![v, w] := by
  let path := fun p : V × ℝ => o + p.2 • (p.1 - o)
  let W := {y | ∀ s ∈ Icc (0 : ℝ) 1, path (y, s) ∈ U}
  have hp : Continuous path := by unfold path; fun_prop
  have hW : IsOpen W := open_tube hp hU
  have hx : x ∈ W := hin
  have hF := density_smooth (o := o) (W := W) hβ (fun _ h => h)
  constructor
  · have hd : ContDiffOn ℝ ∞ (radialTwo o β) W := by
      unfold radialTwo
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact hF.parametric_integral hW isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
    exact (hd.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  · intro v w
    have e := curl_integral hW hx (hF.of_le (by simp)) v w (fun s hs =>
      twoDensity_curl β o x v w s
        ((hβ.contDiffAt (hU.mem_nhds (hin s hs))).differentiableAt (by simp)) (hc s hs))
    unfold radialTwo
    simpa only [one_pow, one_smul, add_sub_cancel, one_mul, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero, twoSlots_apply] using e

/-- The curl of the weighted radial primitive equals the given two-form
on every slice of the closed domain. -/
theorem radialTwo_derivative (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S) (ho : o ∈ S)
    (hβ : Extends S β) (hc : ∀ z ∈ S, extDerivWithin β S z = 0)
    (hx : x ∈ S) :
    DifferentiableWithinAt ℝ (radialTwo o β) S x ∧
      ∀ v w, curl S (radialTwo o β) x v w = β x ![v, w] := by
  obtain ⟨U, g, hU, hu, hg, he⟩ := hβ
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hu (cv.add_smul_sub_mem ho hx ht)
  have clo (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      extDeriv g (o + t • (x - o)) = 0 := by
    have hz := cv.add_smul_sub_mem ho hx ht
    have e := hc _ hz
    rw [extDerivWithin, fderivWithin_congr he (he hz),
      fderivWithin_eq_fderiv (un _ hz)
        ((hg.contDiffAt (hU.mem_nhds (hin t ht))).differentiableAt (by simp))] at e
    exact e
  obtain ⟨hd, e⟩ := radialTwo_ambient hU hg hin clo
  have eq := radialTwo_congr cv ho he
  refine ⟨(hd.hasFDerivAt.hasFDerivWithinAt.congr eq (eq hx)).differentiableWithinAt, ?_⟩
  intro v w
  rw [curl, fderivWithin_congr eq (eq hx), fderivWithin_eq_fderiv (un x hx) hd, he hx]
  exact e v w

/-- The actual exterior derivative of the radial one-form is β. -/
theorem radialTwo_poincare (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S) (ho : o ∈ S)
    (hβ : Extends S β) (hc : ∀ z ∈ S, extDerivWithin β S z = 0) (hx : x ∈ S) :
    extDerivWithin (alternatingOne (radialTwo o β)) S x = β x := by
  obtain ⟨hd, e⟩ := radialTwo_derivative cv un ho hβ hc hx
  exact exterior_one_eq hd (un x hx) e

end GlobalResolutions.Affine