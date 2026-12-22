module

public import GlobalResolutions.AffineRadial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The Poincaré identity within a closed convex set

Differentiate the radial integral in an open tube, then transfer its
relative derivative to the original field by uniqueness within the set.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {U S : Set V} {a x : V} {form : OneForm V}

private theorem integral_derivative {W : Set V} (hW : IsOpen W) (hx : x ∈ W)
    {F : V → ℝ → ℝ} (hF : ContDiffOn ℝ 1 F.uncurry (W ×ˢ Icc 0 1))
    {G : V → ℝ → ℝ} (hG : ∀ u t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (G u) (fderiv ℝ (fun y => F y t) x u) t)
    (L : V →L[ℝ] ℝ) (endpoints : ∀ u, G u 1 - G u 0 = L u) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t) L x := by
  let D := fun t => fderiv ℝ (fun y => F y t) x
  have joint : ContinuousOn (fun p : V × ℝ => fderiv ℝ (fun y => F y p.2) p.1)
      (W ×ˢ Icc 0 1) := (hF.fderiv_left hW (n := 0)).continuousOn
  have hD : ContinuousOn D (Icc (0 : ℝ) 1) :=
    joint.comp (f := fun t => (x, t)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hx, ht⟩)
  have integral : (∫ t in Ioc (0 : ℝ) 1, D t) = L := by
    apply ContinuousLinearMap.ext
    intro u
    have hi : IntervalIntegrable (fun t => D t u) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact hD.clm_apply continuousOn_const
    have step : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (G u) (D t u) t := by
      rw [uIcc_of_le zero_le_one]
      exact hG u
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt step hi
    rw [intervalIntegral.integral_of_le zero_le_one, endpoints] at eq
    have intD : IntegrableOn D (Ioc (0 : ℝ) 1) :=
      hD.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (ContinuousLinearMap.integral_apply intD u).trans eq
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral]
  exact hasFDerivAt_integral_of_contDiffOn (f := F) (hW.mem_nhds hx) isCompact_Icc
    measure_Ioc_lt_top.ne Ioc_subset_Icc_self hF

theorem radial_derivative (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ form U)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ U)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v w,
      fderiv ℝ form (a + t • (x - a)) v w = fderiv ℝ form (a + t • (x - a)) w v) :
    HasFDerivAt (radial a form) (form x) x := by
  let path : V × ℝ → V := fun p => a + p.2 • (p.1 - a)
  let W := {y | ∀ t ∈ Icc (0 : ℝ) 1, path (y, t) ∈ U}
  have hp : ContDiff ℝ 1 path := by unfold path; fun_prop
  have hW : IsOpen W := open_tube hp.continuous hU
  have hx : x ∈ W := hin
  let F := fun (y : V) (t : ℝ) => form (a + t • (y - a)) (y - a)
  have hF : ContDiffOn ℝ 1 F.uncurry (W ×ˢ Icc 0 1) := by
    have maps : MapsTo path (W ×ˢ Icc 0 1) U := fun p h => h.1 p.2 h.2
    have hf1 : ContDiffOn ℝ 1 form U := hf.of_le (by simp)
    exact (hf1.comp hp.contDiffOn maps).clm_apply (contDiffOn_fst.sub (contDiffOn_const (c := a)))
  refine integral_derivative hW hx hF
    (G := fun (u : V) (s : ℝ) => s * form (a + s • (x - a)) u) ?_ (form x) ?_
  · intro u t ht
    exact radial_integrand form a x u t
      ((hf.contDiffAt (hU.mem_nhds (hin t ht))).differentiableAt (by simp)) (hs t ht)
  · intro u
    simp

theorem radial_derivative_within (cv : Convex ℝ S) (un : UniqueDiffOn ℝ S)
    (hform : Extends S form) (ha : a ∈ S)
    (closed : ∀ z ∈ S, ∀ v w, curl S form z v w = 0) (hx : x ∈ S) :
    HasFDerivWithinAt (radial a form) (form x) S x := by
  obtain ⟨W, g, hW, hSW, hg, he⟩ := hform
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hSW (cv.add_smul_sub_mem ha hx ht)
  have symm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (v w : V) :
      fderiv ℝ g (a + t • (x - a)) v w = fderiv ℝ g (a + t • (x - a)) w v := by
    have hz := cv.add_smul_sub_mem ha hx ht
    have e := closed _ hz v w
    rw [curl, fderivWithin_congr he (he hz), fderivWithin_eq_fderiv (un _ hz)
      ((hg.contDiffAt (hW.mem_nhds (hin t ht))).differentiableAt (by simp))] at e
    exact sub_eq_zero.mp e
  have eq : EqOn (radial a form) (radial a g) S := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact congrArg (fun L : V →L[ℝ] ℝ => L (y - a)) (he (cv.add_smul_sub_mem ha hy ht))
  rw [he hx]
  exact (radial_derivative hW hg hin symm).hasFDerivWithinAt.congr eq (eq hx)

end GlobalResolutions.Affine
