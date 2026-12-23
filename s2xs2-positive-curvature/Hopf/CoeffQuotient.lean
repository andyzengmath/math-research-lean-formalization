import Hopf.CoeffQuotientGerm
import Hopf.CoeffRay

/-! # The graph-ray minimum in the interior normal quotient -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

private theorem normal_minimum {K : Path} {b : ℝ} (hb : Window directions b)
    (h : Start K b) (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0)
    (z : Axes) {F : Columns × ℝ → ℝ} (hf : FrameGerm K (center z.val z.property) F) :
    IsLeast (Set.range (fun v ↦ frameValue F (directions z.val v))) (schur (normal hb K) z) := by
  let L := directions z.val
  let f (w : Columns) := F (w,0)
  let g := timeSlope F
  let c := deriv (deriv (fun t ↦ F (0,t))) 0 / 2
  have he : ∀ᶠ v : Four in 𝓝 0, (fun t ↦ normal hb K z t v) = fun t ↦ F (L v,t) := by
    have hv : ∀ᶠ v : Four in 𝓝 0, ‖v‖ < b :=
      continuousAt_id.norm.eventually_lt continuousAt_const (by simpa using hb.size)
    filter_upwards [hv] with v hv
    exact funext fun t ↦ (hf.agrees (frame_eq hb (p := (z,v)) hv).symm t).symm
  have h0 : normal hb K z 0 =ᶠ[𝓝 0] f ∘ L := he.mono fun _ e ↦ congrFun e 0
  have h1 : firstTime (normal hb K) z =ᶠ[𝓝 0] g ∘ L :=
    he.mono fun _ e ↦ congrArg (fun u : ℝ → ℝ ↦ deriv u 0) e
  have h2 : secondTime (normal hb K) z 0 = c := by
    have e := he.self_of_nhds
    rw [map_zero] at e
    exact congrArg (fun u : ℝ → ℝ ↦ deriv (deriv u) 0 / 2) e
  have eH : Tube.hess (normal hb K z 0) 0 = (Tube.hess f 0).bilinearComp L L := by
    rw [Tube.hess, (h0.fderiv (𝕜 := ℝ)).fderiv_eq,← Tube.hess]
    have e := Tube.hess_comp_of_critical (hf.spatial.of_le (by simp))
      (hf.critical (center_flat z.property) h h₁).1
      (L.contDiff.contDiffAt (x := 0) (n := 2)) (map_zero L)
    simpa only [L.fderiv] using e
  have eD : fderiv ℝ (firstTime (normal hb K) z) 0 = (fderiv ℝ g 0).comp L := by
    rw [h1.fderiv_eq]
    simpa only [L.fderiv] using Tube.fderiv_comp_at_zero
      (timeSlope_differentiable hf.smooth) (L.differentiableAt (x := 0)) (map_zero L)
  have hs : ContDiffAt ℝ 2 (normal hb K z 0) 0 := by
    apply ContDiffAt.congr_of_eventuallyEq _ h0
    apply ContDiffAt.comp 0 _ L.contDiff.contDiffAt
    simpa only [map_zero] using hf.spatial.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let Q := velocityValue (normal hb K z 0) (firstTime (normal hb K) z)
    (secondTime (normal hb K) z 0)
  have hQ (v : Four) : Q v = frameValue F (L v) := by
    dsimp only [Q,frameValue,velocityValue]
    rw [eH,eD,h2]
    rfl
  obtain ⟨attain,lower⟩ := velocity_minimum hs ((bundle hb h).positive z)
    (firstTime (normal hb K) z) (secondTime (normal hb K) z 0)
  exact ⟨⟨_,(hQ _).symm.trans attain⟩,fun _ ⟨v,hv⟩ ↦ (lower v).trans_eq ((hQ v).trans hv)⟩

/-- For interior anchors, four graph slopes realize every normal velocity modulo
flat velocities, so their joint plane and time coefficients attain the Schur value. -/
theorem ray_minimum {b : ℝ} {K : Path} (hb : Window directions b) (h : Start K b)
    (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0)
    (z : Axes) (hi : |dot z.val.1.1 z.val.1.2| < 1) :
    IsLeast (Set.range (rayCoeff K z)) (schur (normal hb K) z) := by
  let x := center z.val z.property
  obtain ⟨F,hf⟩ := h.frameGerm hb.size x
  have hx : OnTorus x := center_flat z.property
  have ray (v : Four) : rayCoeff K z v = frameValue F (slopeVector z.val.2 v) := by
    rw [← slopeRay_speed]
    exact hf.curve hx h h₁ (slopeRay_curve z v) (slopeRay_zero z v)
  obtain ⟨⟨v,attain⟩,lower⟩ := normal_minimum hb h h₁ z hf
  have ht := directions_normal.transverse z.val z.property
  obtain ⟨q,hq,_⟩ := slope_complement z.property (abs_lt.mp hi).1 (abs_lt.mp hi).2
    _ (ht.tangent v)
  refine ⟨⟨q,(ray q).trans ((hf.value_eq hx h h₁ hq).symm.trans attain)⟩,?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨w,hw⟩ := ht.cover _ (slope_tangent z.property u)
  exact (lower ⟨w,rfl⟩).trans_eq ((hf.value_eq hx h h₁ hw).symm.trans (ray u).symm)

end Hopf.Ambient.Reduction.Auxiliary
