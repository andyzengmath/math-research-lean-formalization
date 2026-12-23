import Hopf.LimitChange

/-!
# The logarithm of a transported radial curve
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {t s c : ℝ} {p v : E} {f g : E → E}

theorem shoot_distance (ht : 0 ≤ t) (hp : unitSphereProduct p) (hv : tangentAt p v) :
    ∀ᶠ r in 𝓝 (0 : ℝ), distance (metric t) p (shoot t p (r • v)) ^ 2 =
      r^2 * metric t p v v := by
  obtain ⟨L,hL⟩ := log_exists ht hp
  have h₀ : Tendsto (fun r : ℝ ↦ r • v) (𝓝 0) (𝓝 (0 : E)) := by
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).smul
      (tendsto_const_nhds (x := v))
  have hs : ContDiffAt ℝ ∞ (shoot t p) 0 := shoot_smooth ht contDiffAt_const contDiffAt_id
  have h₁ : Tendsto (fun r : ℝ ↦ shoot t p (r • v)) (𝓝 0) (𝓝 p) := by
    simpa only [shoot_zero] using! hs.continuousAt.tendsto.comp h₀
  have e : Tendsto (fun r : ℝ ↦ (p,r • v)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds h₀
  filter_upwards [e.eventually hL.left,h₁.eventually (hL.square_near ht).self_of_nhds.2]
    with r hl hr
  have hu : unitSphereProduct (shoot t p (r • v)) := by
    rw [shoot_tangent ht hv]
    exact flow_unit _ _ _ _ hp
  change L p (shoot t p (r • v)) = r • v at hl
  rw [hr hp hu,square,hl,map_smul,map_smul]
  change r * (r * metric t p v v) = _
  rw [sq,mul_assoc]

theorem shoot_rate_zero (ht : 0 ≤ t) (p v : E) (hp : unitSphereProduct p) :
    HasDerivAt (fun r : ℝ ↦ shoot t p (r • v)) v 0 := by
  have h : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hs : ContDiffAt ℝ ∞ (shoot t p) 0 := shoot_smooth ht contDiffAt_const contDiffAt_id
  have d := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h (by simp)
  rw [shoot_deriv_zero ht hp] at d
  exact d

/-- Near the center the logarithm of an image curve has the scaled radius
and the image velocity prescribed by the two homothety laws. -/
theorem Scales.radial_data (he : Scales s t c f) (h : Change f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : unitSphereProduct p) (hv : tangentAt p v) :
    let q := f p
    let K := c * metric s p v v
    ∃ w : ℝ → E, w 0 = 0 ∧ HasDerivAt w (fderiv ℝ f p v) 0 ∧
      (∀ᶠ r in 𝓝 0, f (shoot s p (r • v)) = shoot t q (w r)) ∧
      (∀ᶠ r in 𝓝 0, DifferentiableAt ℝ w r ∧ tangentAt q (w r) ∧
        tangentAt q (deriv w r)) ∧
      (∀ᶠ r in 𝓝 0, metric t q (w r) (w r) = r^2 * K) ∧
      (∀ᶠ r in 𝓝 0, let y := fderiv ℝ (shoot t q) (w r) (deriv w r)
        metric t (shoot t q (w r)) y y = K) := by
  let q := f p
  let X (r : ℝ) := shoot s p (r • v)
  have hq := h.map hp
  obtain ⟨L,hL⟩ := log_exists ht hq
  let Y := f ∘ X
  let w := L q ∘ Y
  have hX (r : ℝ) : unitSphereProduct (X r) := by
    rw [show X r = _ from shoot_tangent hs hv r]
    exact flow_unit _ _ _ _ hp
  have hd (r : ℝ) : DifferentiableAt ℝ X r :=
    (shoot_velocity hs hp hv r).differentiableAt
  have dy (r : ℝ) :
      HasDerivAt Y (fderiv ℝ f (X r) (deriv X r)) r :=
    (h.differential (hX r)).comp_hasDerivAt r (hd r).hasDerivAt
  have h₀ : Y 0 = q := by simp [Y,X,q]
  have du : HasDerivAt Y (fderiv ℝ f p v) 0 :=
    (h.differential hp).comp_hasDerivAt_of_eq 0 (shoot_rate_zero hs p v hp) (by simp [X])
  have hl : ContDiffAt ℝ ∞ (L q) q :=
    hL.smooth.self_of_nhds.comp q (f := fun z ↦ (q,z)) (by fun_prop)
  have dh := (hl.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) du h₀.symm
  rw [hL.center ht hq] at dh
  have hlim : Tendsto Y (𝓝 0) (𝓝 q) := by rw [← h₀]; exact du.continuousAt
  have hy : Tendsto (fun a ↦ (q,Y a)) (𝓝 0) (𝓝 (q,q)) :=
    tendsto_const_nhds.prodMk_nhds hlim
  have htang : ∀ᶠ r in 𝓝 0, tangentAt q (w r) :=
    (hy.eventually (hL.tangent ht)).mono fun r hr ↦ hr hq (h.map (hX r))
  have hdiff : ∀ᶠ r in 𝓝 0, DifferentiableAt ℝ w r := by
    filter_upwards [hy.eventually hL.smooth] with r hr
    exact (hr.differentiableAt (by simp)).comp r (f := fun a ↦ (q,Y a))
      ((differentiableAt_const q).prodMk (dy r).differentiableAt)
  have hyw : Y =ᶠ[𝓝 0] shoot t q ∘ w :=
    (hy.eventually hL.right).mono fun _ hr ↦ hr.symm
  refine ⟨w,?_,dh,hyw,?_,?_,?_⟩
  · change L q (Y 0) = 0
    rw [h₀]
    exact hL.zero
  · filter_upwards [hdiff,htang.eventually_nhds] with r d hr
    exact ⟨d,hr.self_of_nhds,tangent_deriv hq hr d⟩
  · filter_upwards [shoot_distance hs hp hv,hlim.eventually (hL.square_near ht).self_of_nhds.2]
      with r dr hsq
    change square t L q (Y r) = _
    rw [← hsq hq (h.map (hX r)),show Y r = f (X r) from rfl,
      he _ _ hp (hX r),show X r = shoot s p (r • v) from rfl,dr]
    ring
  · filter_upwards [hdiff,hyw.eventuallyEq_nhds] with r dr hr
    have st : ContDiffAt ℝ ∞ (shoot t q) (w r) := shoot_smooth ht contDiffAt_const contDiffAt_id
    have d := (st.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r dr.hasDerivAt
    have hx := curve_tangent (Eventually.of_forall hX) (hd r).hasDerivAt
    have eq : shoot t q (w r) = Y r := hr.self_of_nhds.symm
    dsimp only
    rw [← d.deriv, ← hr.deriv_eq, (dy r).deriv,eq]
    exact (he.square_metric hs ht h (hX r) hx).trans (congrArg (c * ·) (shoot_speed hs hp hv r))

end Hopf.Ambient.Cheeger.Parametric.Comparison
