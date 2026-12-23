import Hopf.LimitSmooth

/-!
# Diffeomorphisms and speeds on the product of spheres
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Only the values and jets along the product matter. The two extensions can be
arbitrary away from a neighborhood of it. -/
structure Change (f g : E → E) : Prop where
  maps : MapPair f g
  smooth : ∀ p, unitSphereProduct p → ContDiffAt ℝ ∞ f p
  backward : ∀ p, unitSphereProduct p → ContDiffAt ℝ ∞ g p

/-- Pullback on the two-sphere product with one constant multiplying the metric. -/
def Pulls (G H : E → Form) (c : ℝ) (f : E → E) : Prop :=
  ∀ p, unitSphereProduct p → ∀ u v, tangentAt p u → tangentAt p v →
    H (f p) (fderiv ℝ f p u) (fderiv ℝ f p v) = c * G p u v

def Homothetic (G H : E → Form) : Prop :=
  ∃ (f g : E → E) (c : ℝ), Change f g ∧ 0 < c ∧ Pulls G H c f

variable {f g : E → E} {p u v : E} {G H : E → Form} {s t c : ℝ}

theorem Change.swap (h : Change f g) : Change g f :=
  ⟨h.maps.swap,h.backward,h.smooth⟩

theorem Change.map (h : Change f g) (hp : unitSphereProduct p) :
    unitSphereProduct (f p) := (h.maps p hp).1

theorem Change.left (h : Change f g) (hp : unitSphereProduct p) : g (f p) = p :=
  (h.maps p hp).2.2.1

theorem Change.inj (h : Change f g) : InjOn f {p | unitSphereProduct p} := by
  intro p hp q hq e
  exact (h.left hp).symm.trans ((congrArg g e).trans (h.left hq))

theorem Change.differential (h : Change f g) (hp : unitSphereProduct p) :
    HasFDerivAt f (fderiv ℝ f p) p :=
  ((h.smooth p hp).differentiableAt (by simp)).hasFDerivAt

theorem Change.tangent (h : Change f g) (hp : unitSphereProduct p) (hu : tangentAt p u) :
    tangentAt (f p) (fderiv ℝ f p u) := by
  obtain ⟨w,hw,rfl,_,hd⟩ := sphere_realized hp hu
  exact sphere_velocity (c := f ∘ w) (fun s ↦ h.map (hw s))
    ((h.differential hp).comp_hasDerivAt (0 : ℝ) hd)

theorem Change.cancel (h : Change f g) (hp : unitSphereProduct p) (hu : tangentAt p u) :
    fderiv ℝ g (f p) (fderiv ℝ f p u) = u := by
  obtain ⟨w,hw,rfl,_,hd⟩ := sphere_realized hp hu
  have d := ((h.swap.differential (h.map hp)).comp (w 0) (h.differential hp)).comp_hasDerivAt
    (0 : ℝ) hd
  have e : (g ∘ f) ∘ w = w := funext fun a ↦ h.left (hw a)
  exact d.unique (by rw [e]; exact hd)

theorem Pulls.swap (e : Pulls G H c f) (h : Change f g) (hc : 0 < c) : Pulls H G c⁻¹ g := by
  intro p hp u v hu hv
  have u' := h.swap.tangent hp hu
  have v' := h.swap.tangent hp hv
  have he := e _ (h.swap.map hp) _ _ u' v'
  rw [h.swap.cancel hp hu,h.swap.cancel hp hv,h.swap.left hp] at he
  rw [he, inv_mul_cancel_left₀ hc.ne']

theorem Homothetic.swap (h : Homothetic G H) : Homothetic H G := by
  obtain ⟨f,g,c,h,hc,he⟩ := h
  exact ⟨g,f,_,h.swap,inv_pos.mpr hc,he.swap h hc⟩

theorem distance_speed (ht : 0 ≤ t) {w : ℝ → E} (hw : ∀ r, unitSphereProduct (w r))
    (hd : HasDerivAt w v 0) :
    Tendsto (fun r ↦ r⁻¹ * (r⁻¹ * distance (metric t) (w 0) (w r) ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (metric t (w 0) v v)) := by
  obtain ⟨L,h⟩ := log_exists ht (hw 0)
  have hl : ContDiffAt ℝ ∞ (L (w 0)) (w 0) :=
    h.smooth.self_of_nhds.comp _ (f := fun x ↦ (w 0,x)) (by fun_prop)
  have d := (hl.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  rw [h.center ht (hw 0), ContinuousLinearMap.id_apply] at d
  have e : Tendsto (fun r : ℝ ↦ r⁻¹ • L (w 0) (w r)) (𝓝[≠] 0) (𝓝 v) := by
    simpa only [Function.comp_apply,h.zero,sub_zero,zero_add] using
      hasDerivAt_iff_tendsto_slope_zero.mp d
  have hq : Continuous (fun u ↦ metric t (w 0) u u) := by fun_prop
  apply (hq.continuousAt.tendsto.comp e).congr'
  have hy := hd.continuousAt.eventually (h.square_near ht).self_of_nhds.2
  filter_upwards [hy.filter_mono nhdsWithin_le_nhds] with r hr
  simp only [Function.comp_apply,hr (hw 0) (hw r),square,map_smul,smul_eq_mul]
  rfl

theorem Scales.square_metric (hs : 0 ≤ s) (ht : 0 ≤ t) (e : Scales s t c f)
    (h : Change f g) (hp : unitSphereProduct p) (hu : tangentAt p u) :
    metric t (f p) (fderiv ℝ f p u) (fderiv ℝ f p u) = c * metric s p u u := by
  obtain ⟨w,hw,rfl,_,hd⟩ := sphere_realized hp hu
  have dt := distance_speed ht (w := f ∘ w) (fun r ↦ h.map (hw r))
    ((h.differential hp).comp_hasDerivAt (0 : ℝ) hd)
  have ds := (distance_speed hs hw hd).const_mul c
  apply tendsto_nhds_unique_of_eventuallyEq dt ds
  filter_upwards with r
  simp only [Function.comp_apply,e _ _ hp (hw r)]
  ring

theorem Scales.pulls (hs : 0 ≤ s) (ht : 0 ≤ t) (e : Scales s t c f)
    (h : Change f g) : Pulls (metric s) (metric t) c f := by
  intro p hp u v hu hv
  have add (x y z : Vec) : dot x (y+z) = dot x y + dot x z := dot_add_right _ _ _
  have huv : tangentAt p (u+v) :=
    ⟨by simp [add,hu.1,hv.1],by simp [add,hu.2,hv.2]⟩
  have hvv := e.square_metric hs ht h hp huv
  have sum (A B : Covector) (z : E) : (A+B) z = A z + B z := rfl
  simp only [map_add,sum] at hvv
  rw [metric_symm ht (f p) (fderiv ℝ f p v) (fderiv ℝ f p u), metric_symm hs p v u,
    e.square_metric hs ht h hp hu, e.square_metric hs ht h hp hv] at hvv
  linarith only [hvv]

theorem change_of_distance (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 < c)
    {K : ℝ} (h : MapPair f g) (hf : Controlled K f) (hg : Controlled K g)
    (e : Scales s t c f) : Change (f ∘ retract) (g ∘ retract) :=
  ⟨h.extended, fun _ hp ↦ smooth_distance_map hs ht e h hf hg hp,
    fun _ hq ↦ smooth_distance_map ht hs (e.swap h hc) h.swap hg hf hq⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
