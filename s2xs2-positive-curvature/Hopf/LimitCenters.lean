import Hopf.LimitRadius

/-!
# Nearby squared distances separate all tangent directions
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {p q v : E} {t : ℝ} {L : E → E → E}

theorem LogAt.smooth_square (h : LogAt t p L) (ht : 0 ≤ t) :
    Tube.SmoothNear (Function.uncurry (square t L)) (p,p) := by
  filter_upwards [h.smooth] with z hz
  exact ((smooth_metric contDiffAt_const contDiffAt_fst ht).clm_apply hz).clm_apply hz

theorem LogAt.smooth_fixed (h : LogAt t p L) (ht : 0 ≤ t) :
    ∀ᶠ x in 𝓝 p, Tube.SmoothNear (square t L x) p := by
  have hn : Tendsto (fun x ↦ (x,p)) (𝓝 p) (𝓝 (p,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hn.eventually (h.smooth_square ht).eventually_nhds] with x hx
  have hn' : Tendsto (fun y ↦ (x,y)) (𝓝 p) (𝓝 (x,p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hn'.eventually hx] with y hy
  exact hy.comp y (f := fun z ↦ (x,z)) (by fun_prop)

theorem LogAt.center_derivative (h : LogAt t p L) (ht : 0 ≤ t) (hp : unitSphereProduct p)
    {c : ℝ → E} (hc : c 0 = p) (hd : HasDerivAt c v 0) :
    HasDerivAt (fun r ↦ L (c r) p) (-v) 0 := by
  let D := fderiv ℝ (Function.uncurry L) (p,p)
  have d : HasFDerivAt (Function.uncurry L) D (p,p) :=
    (h.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have e : D (0,v) = v := by
    have hh := (d.comp p (hasFDerivAt_prodMk_right p p)).fderiv
    change fderiv ℝ (L p) p = _ at hh
    rw [h.center ht hp] at hh
    exact (DFunLike.congr_fun hh v).symm
  have hcc : HasDerivAt (fun r ↦ (c r,c r)) (v,v) 0 := hd.prodMk hd
  have hcp : HasDerivAt (fun r ↦ (c r,p)) (v,(0 : E)) 0 :=
    hd.prodMk (hasDerivAt_const (0 : ℝ) p)
  have dd : HasDerivAt (fun r ↦ L (c r) (c r)) (D (v,v)) 0 :=
    d.comp_hasDerivAt_of_eq (0 : ℝ) hcc (by simp [hc])
  have hz : (fun r ↦ L (c r) (c r)) =ᶠ[𝓝 0] fun _ ↦ 0 :=
    (show Tendsto c (𝓝 0) (𝓝 p) by rw [← hc]; exact hd.continuousAt).eventually h.diagonal
  have h₀ := dd.unique ((hasDerivAt_const 0 (0 : E)).congr_of_eventuallyEq hz)
  have ha : HasDerivAt (fun r ↦ L (c r) p) (D (v,0)) 0 :=
    d.comp_hasDerivAt_of_eq (0 : ℝ) hcp (by simp [hc])
  apply ha.congr_deriv
  rw [show (v,(0 : E)) = (v,v) - (0,v) by simp, map_sub,h₀,e,zero_sub]

private theorem square_deriv (ht : 0 ≤ t) (hL : DifferentiableAt ℝ (L q) p) (v : E) :
    fderiv ℝ (square t L q) p v =
      2 * metric t q (L q p) (fderiv ℝ (L q) p v) := by
  have h := ((metric t q).hasFDerivAt.comp p hL.hasFDerivAt).clm_apply hL.hasFDerivAt
  rw [show square t L q = (fun x ↦ (metric t q ∘ L q) x (L q x)) from rfl,h.fderiv]
  change metric t q (L q p) (fderiv ℝ (L q) p v) +
    metric t q (fderiv ℝ (L q) p v) (L q p) = _
  rw [metric_symm ht q _ (L q p),two_mul]

/-- Moving a center in direction v differentiates the v-component of the
squared-distance differential to minus twice the metric square of v. -/
theorem LogAt.separates (h : LogAt t p L) (ht : 0 ≤ t) (hp : unitSphereProduct p)
    (hv : tangentAt p v) (hne : v ≠ 0) {P : E → Prop} (hP : ∀ᶠ q in 𝓝 p, P q) :
    ∃ q, unitSphereProduct q ∧ P q ∧ Tube.SmoothNear (square t L q) p ∧
      fderiv ℝ (square t L q) p v ≠ 0 := by
  obtain ⟨c,hc,h₀,hs,hd⟩ := sphere_realized hp hv
  have hu := h.center_derivative ht hp h₀ hd
  have hm : ContDiffAt ℝ ∞ (fun r ↦ metric t (c r)) 0 :=
    smooth_metric contDiffAt_const hs.contDiffAt ht
  let V (r : ℝ) := fderiv ℝ (L (c r)) p v
  have hV : ContDiffAt ℝ ∞ V 0 := by
    have de : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ (L x) p) p :=
      h.smooth.self_of_nhds.fderiv (g := fun _ ↦ p) contDiffAt_const (by simp)
    have e := de.clm_apply (contDiffAt_const (c := v))
    have e' : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ (L x) p v) (c 0) := by
      rw [h₀]
      exact e
    exact e'.comp 0 hs.contDiffAt
  have dk := (((hm.differentiableAt (by simp)).hasDerivAt.clm_apply hu).clm_apply
    (hV.differentiableAt (by simp)).hasDerivAt)
  by_contra! hx
  have hc' : Tendsto c (𝓝 0) (𝓝 p) := h₀ ▸ hd.continuousAt.tendsto
  have hn : Tendsto (fun x ↦ (x,p)) (𝓝 p) (𝓝 (p,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hz : (fun r ↦ metric t (c r) (L (c r) p) (V r)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hc'.eventually hP,hc'.eventually (h.smooth_fixed ht),
      hc'.eventually (hn.eventually h.smooth)] with r hr hk hl
    have df : ContDiffAt ℝ ∞ (L (c r)) p :=
      hl.comp p (f := fun y ↦ (c r,y)) (by fun_prop)
    have e := hx _ (hc r) hr hk
    rw [square_deriv ht (df.differentiableAt (by simp)),mul_eq_zero] at e
    exact e.resolve_left two_ne_zero
  have hzero := dk.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hz)
  have e : V 0 = v := by simp only [V,h₀,h.center ht hp,ContinuousLinearMap.id_apply]
  have he : metric t p v v = 0 := by simpa [h₀,h.zero,e] using hzero
  exact (metric_pos ht p v hne).ne' he

end Hopf.Ambient.Cheeger.Parametric.Comparison
