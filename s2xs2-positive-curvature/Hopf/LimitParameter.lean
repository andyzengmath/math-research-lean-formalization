import Hopf.LimitAxes
import Hopf.LimitLines
import Hopf.LimitPeriods
import Hopf.LimitDistortion

/-!
# Uniqueness of the Cheeger parameter under homothety
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {f g : E → E} {s t c : ℝ} {p : E} {m n : Vec}

private theorem near_self (G : E → Form) : Near ((1 : ℝ) • G) G 0 := by
  intro p hp v hv
  simp

private theorem pull_distance_le (hs : 0 ≤ s) (hc : 0 < c)
    (h : Change f g) (e : Pulls (metric s) (metric t) c f) {x y : E}
    (hx : unitSphereProduct x) (hy : unitSphereProduct y) :
    distance (metric t) (f x) (f y) ≤ Real.sqrt c * distance (metric s) x y := by
  obtain ⟨_,_,hb⟩ := cheeger_bounds hs
  simpa using distortion zero_lt_one zero_lt_one hc zero_lt_one le_rfl zero_lt_one
    (by norm_num) hb.joined (near_self (metric s)) (near_self (metric t))
    (fun _ ↦ h.map) h.smooth (fun p hp v hv ↦ e p hp v v hv hv) _ _ hx hy

theorem Pulls.scales (e : Pulls (metric s) (metric t) c f)
    (h : Change f g) (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 < c) : Scales s t c f := by
  intro x y hx hy
  have lo := pull_distance_le ht (inv_pos.mpr hc) h.swap (e.swap h hc) (h.map hx) (h.map hy)
  rw [h.left hx,h.left hy,Real.sqrt_inv,le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)] at lo
  rw [le_antisymm (pull_distance_le hs hc h e hx hy) lo, mul_pow,Real.sq_sqrt hc.le]

/-- Both component signs of the diagonal are allowed. A period of a line is
preserved in both directions since the map is injective on the sphere product. -/
theorem Scales.parameter_at (he : Scales s t c f) (h : Change f g)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) (hd : Diagonal p) :
    c = 1 ∧ s = t := by
  have hg := he.pulls hs.le ht.le h
  obtain ⟨n,hn,hb,hL,_⟩ := hg.axes h hs ht hc hp hm ha
  refine parameter_of_lines hs ht hc hp (h.map hp) hm hn ha hb hd
    (hg.diagonal h hs ht hc hp hd) (fderiv ℝ f p) (hg p hp) ?_
  intro a b
  obtain ⟨x,y,hD⟩ := hL a b
  have hu (r) := (angular_valid hp ha a b r).1
  have eq (r) : f (angularLine p m a b r) = angularLine (f p) n x y r :=
    congrFun (he.lines h hs.le ht.le hp ha hb hD) r
  refine ⟨x,y,hD,fun r ↦ ?_,fun r hr ↦ ?_⟩
  · rw [← eq]
    exact ⟨congrArg f,fun e ↦ h.inj (hu r) hp e⟩
  · rw [← eq]
    exact hg.diagonal h hs ht hc (hu r) hr

theorem Scales.parameter (he : Scales s t c f) (h : Change f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 < c) : s = t := by
  rcases hs.eq_or_lt with hs|hs
  · subst s
    rcases ht.eq_or_lt with ht|ht
    · exact ht
    exact (no_product_pullback (he.pulls le_rfl ht.le h) h ht hc).elim
  rcases ht.eq_or_lt with ht|ht
  · subst t
    exact (no_product_pullback (he.pulls hs.le le_rfl h |>.swap h hc) h.swap hs
      (inv_pos.mpr hc)).elim
  have hp : unitSphereProduct ((eA,eA) : E) := by norm_num [unitSphereProduct,dot,eA]
  have hm : dot (eC : Vec) eC = 1 := by norm_num [dot,eC]
  have ha : aligned eC (eA,eA) := by norm_num [aligned,dot,eA,eC]
  exact (he.parameter_at h hs ht hc hp hm ha (Or.inl rfl)).2

theorem parameter_of_homothety (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Homothetic (metric s) (metric t)) : s = t := by
  obtain ⟨f,g,c,h,hc,e⟩ := h
  exact (e.scales h hs ht hc).parameter h hs ht hc

end Hopf.Ambient.Cheeger.Parametric.Comparison
