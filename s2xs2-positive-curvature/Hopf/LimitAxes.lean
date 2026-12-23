import Hopf.LimitCurvature
import Hopf.FixedTorus

/-!
# Transport of the angular two-plane
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {p q : E} {m n : Vec} {f g : E → E} {s t c : ℝ}

private theorem split_angular (p : E) (m : Vec) (a b : ℝ) :
    torusVector p m a b = a • torusU p m + b • torusV p m := by
  change (a • cross m p.1,b • cross m p.2) =
    a • (cross m p.1,(0 : Vec)) + b • ((0 : Vec),cross m p.2)
  simp

private theorem angular_flat (hp : unitSphereProduct p) (hm : dot m m = 1)
    (ha : aligned m p) : Flat (plane (torusFrame p m hp hm ha.1 ha.2)) := by
  apply (flat_iff _).mpr
  have h (u : Vec) : dot m (cross m u) = 0 := by simp [dot,cross]; ring
  refine ⟨m,hm,ha,?_,?_⟩
  · change aligned m (torusU p m)
    simp [aligned,torusU,h,show dot m zero3 = 0 by simp [dot,zero3]]
  · change aligned m (torusV p m)
    simp [aligned,torusV,h,show dot m zero3 = 0 by simp [dot,zero3]]

private theorem same_span {x y : Frame ℝ} (he : plane x = plane y) (a b : ℝ) :
    ∃ d e : ℝ, a • x.u + b • x.v = d • y.u + e • y.v := by
  have hs : a • x.u + b • x.v ∈ (plane x).W :=
    Submodule.mem_span_pair.mpr ⟨a,b,rfl⟩
  rw [he] at hs
  obtain ⟨d,e,h⟩ := Submodule.mem_span_pair.mp hs
  exact ⟨d,e,h.symm⟩

/-- The entire angular plane at a point maps onto a single angular plane,
even when the point supports more than one such plane. -/
theorem Pulls.axes (e : Pulls (metric s) (metric t) c f) (h : Change f g)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) :
    ∃ n, dot n n = 1 ∧ aligned n (f p) ∧
      (∀ a b : ℝ, ∃ d e, fderiv ℝ f p (torusVector p m a b) = torusVector (f p) n d e) ∧
      (∀ d e : ℝ, ∃ a b, fderiv ℝ f p (torusVector p m a b) = torusVector (f p) n d e) := by
  let x := torusFrame p m hp hm ha.1 ha.2
  have hz : Parametric.curvature s (plane x) = 0 :=
    (plane_zero_iff hs _).mpr (angular_flat hp hm ha)
  rw [e.curvature h hs.le ht.le hc, mul_eq_zero, or_iff_right hc.ne',
    plane_zero_iff ht,flat_iff] at hz
  obtain ⟨n,hn,hq,hu,hv⟩ := hz
  let y := torusFrame (f p) n (h.map hp) hn hq.1 hq.2
  have he : plane (h.frame x) = plane y := by
    obtain ⟨a,b,d,e,hu',hv',hd⟩ := Deformation.angular_basis (x := h.frame x) hn hq hu hv
    exact plane_eq_iff.mpr ⟨rfl,a,b,d,e,hd,hu',hv'⟩
  refine ⟨n,hn,hq,fun a b ↦ ?_,fun d e ↦ ?_⟩
  · obtain ⟨d,e,h₁⟩ := same_span he a b
    refine ⟨d,e,?_⟩
    rw [split_angular,split_angular,map_add,map_smul,map_smul]
    exact h₁
  · obtain ⟨a,b,h₁⟩ := same_span he.symm d e
    refine ⟨a,b,?_⟩
    rw [split_angular,split_angular,map_add,map_smul,map_smul]
    exact h₁.symm

end Hopf.Ambient.Cheeger.Parametric.Comparison
