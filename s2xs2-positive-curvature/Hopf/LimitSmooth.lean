import Hopf.LimitRetract
import Hopf.LimitCenters
import Hopf.LimitRecovery

/-!
# Smoothness from the local squared distances
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- The square of the distance has a fixed positive multiplier. -/
def Scales (s t c : ℝ) (f : E → E) : Prop :=
  ∀ x y, unitSphereProduct x → unitSphereProduct y →
    distance (metric t) (f x) (f y) ^ 2 = c * distance (metric s) x y ^ 2

variable {s t c K : ℝ} {p v : E} {f g : E → E} {L : E → E → E}

theorem MapPair.swap (h : MapPair f g) : MapPair g f :=
  fun x hx ↦ ⟨(h x hx).2.1,(h x hx).1,(h x hx).2.2.2,(h x hx).2.2.1⟩

theorem MapPair.extended (h : MapPair f g) : MapPair (f ∘ retract) (g ∘ retract) := by
  intro x hx
  obtain ⟨hf,hg,hgf,hfg⟩ := h x hx
  simpa only [Function.comp_apply, retract_fixed hx,retract_fixed hf,retract_fixed hg]
    using And.intro hf (And.intro hg (And.intro hgf hfg))

theorem Scales.swap (h : Scales s t c f) (hp : MapPair f g) (hc : 0 < c) :
    Scales t s c⁻¹ g := by
  intro x y hx hy
  have e := h _ _ (hp x hx).2.1 (hp y hy).2.1
  rw [(hp x hx).2.2.2,(hp y hy).2.2.2] at e
  rw [e,inv_mul_cancel_left₀ hc.ne']

theorem Scales.extended (h : Scales s t c f) : Scales s t c (f ∘ retract) := by
  intro x y hx hy
  simpa only [Function.comp_apply,retract_fixed hx,retract_fixed hy] using h x y hx hy

theorem LogAt.square_near (h : LogAt t p L) (ht : 0 ≤ t) :
    ∀ᶠ x in 𝓝 p, Tube.SmoothNear (square t L x) p ∧
      ∀ᶠ y in 𝓝 p, unitSphereProduct x → unitSphereProduct y →
        distance (metric t) x y ^ 2 = square t L x y := by
  obtain ⟨_,_,hb⟩ := cheeger_bounds ht
  have hs := h.squared_distance ht hb
  have h₁ : Tendsto (fun x ↦ (x,p)) (𝓝 p) (𝓝 (p,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.smooth_fixed ht,h₁.eventually hs.eventually_nhds] with x hx he
  have h₂ : Tendsto (fun y ↦ (x,y)) (𝓝 p) (𝓝 (x,p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨hx,h₂.eventually he⟩

private theorem radial_test {F : E → E} (hu : ∀ᶠ y in 𝓝 p, unitSphereProduct (F y))
    (hv : ¬ tangentAt (F p) v) :
    ∃ g : E → ℝ, Tube.SmoothNear g (F p) ∧ ContDiffAt ℝ ∞ (g ∘ F) p ∧
      fderiv ℝ g (F p) v ≠ 0 := by
  let h (A : E →L[ℝ] Vec) (x : E) := dot (A x) (A x)
  have test (A : E →L[ℝ] Vec) (hA : ∀ x, unitSphereProduct x → h A x = 1)
      (hn : dot (A (F p)) (A v) ≠ 0) :
      Tube.SmoothNear (h A) (F p) ∧ ContDiffAt ℝ ∞ (h A ∘ F) p ∧
        fderiv ℝ (h A) (F p) v ≠ 0 := by
    have hs (x : E) : ContDiffAt ℝ ∞ (h A) x :=
      smooth_dot A.contDiff.contDiffAt A.contDiff.contDiffAt
    refine ⟨Eventually.of_forall hs,contDiffAt_const.congr_of_eventuallyEq
      (hu.mono fun y hy ↦ hA (F y) hy),?_⟩
    have dl : HasDerivAt (fun r : ℝ ↦ F p + r • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (F p)
    have d := A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dl
    have d' : HasDerivAt (fun r : ℝ ↦ h A (F p + r • v)) (fderiv ℝ (h A) (F p) v) 0 :=
      ((hs _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dl (by simp)
    rw [d'.unique (derivDot d d)]
    simp only [zero_smul,add_zero,dot_comm (A v),← two_mul]
    exact mul_ne_zero two_ne_zero hn
  by_cases e : dot (F p).1 v.1 = 0
  · exact ⟨_,test (ContinuousLinearMap.snd ℝ Vec Vec) (fun _ h ↦ h.2) (fun u ↦ hv ⟨e,u⟩)⟩
  exact ⟨_,test (ContinuousLinearMap.fst ℝ Vec Vec) (fun _ h ↦ h.1) e⟩

/-- Squared distances to nearby points, together with the two unit equations,
detect every nonzero ambient velocity. Their pullbacks are smooth. -/
theorem smooth_distance_map (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Scales s t c f)
    (hm : MapPair f g) (hf : Controlled K f) (hg : Controlled K g)
    (hp : unitSphereProduct p) : ContDiffAt ℝ ∞ (f ∘ retract) p := by
  have hq := (hm p hp).1
  have he : (f ∘ retract) p = f p := by simp [retract_fixed hp]
  have h₁ : Tendsto (f ∘ retract) (𝓝 p) (𝓝 (f p)) :=
    he ▸ (hf.continuous_retract hp).tendsto
  have h₂ : Tendsto (g ∘ retract) (𝓝 (f p)) (𝓝 p) := by
    simpa only [Function.comp_apply, retract_fixed hq, (hm p hp).2.2.1]
      using (hg.continuous_retract hq).tendsto
  have h₃ : Tendsto retract (𝓝 p) (𝓝 p) := by
    simpa only [retract_fixed hp] using (retract_smooth hp).continuousAt.tendsto
  apply recover_by_tests (hf.continuous_retract hp)
  intro v hv
  by_cases heq : tangentAt (f p) v
  · obtain ⟨L,hL⟩ := log_exists hs hp
    obtain ⟨T,hT⟩ := log_exists ht hq
    obtain ⟨y,hy,⟨hty,hsy⟩,hsmooth,hd⟩ := hT.separates ht hq heq hv
      ((hT.square_near ht).and (h₂.eventually (hL.square_near hs)))
    change Tube.SmoothNear (square s L (g (retract y))) p ∧ _ at hsy
    simp only [Function.comp_apply, retract_fixed hy] at hsy
    rw [he]
    refine ⟨_,hsmooth,?_,hd⟩
    have smooth : ContDiffAt ℝ ∞ (fun z ↦ c * square s L (g y) (retract z)) p := by
      have h' := hsy.1.self_of_nhds
      apply contDiffAt_const.mul
      exact (show ContDiffAt ℝ ∞ (square s L (g y)) (retract p) by
        rwa [retract_fixed hp]).comp p (retract_smooth hp)
    apply smooth.congr_of_eventuallyEq
    filter_upwards [retract_unit hp, h₁.eventually hty.2, h₃.eventually hsy.2]
      with z hz hTz hLz
    have hgy := (hm y hy).2.1
    simp only [Function.comp_apply] at hTz
    have e := h _ _ hgy hz
    rw [(hm y hy).2.2.2, hTz hy (hm _ hz).1, hLz hgy hz] at e
    exact e
  · have hu : ∀ᶠ y in 𝓝 p, unitSphereProduct ((f ∘ retract) y) :=
      (retract_unit hp).mono fun _ hy ↦ (hm _ hy).1
    exact radial_test hu (by rw [he]; exact heq)

end Hopf.Ambient.Cheeger.Parametric.Comparison
