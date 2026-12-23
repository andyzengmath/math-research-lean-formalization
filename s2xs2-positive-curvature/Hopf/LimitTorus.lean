import Hopf.LimitParameter
import Hopf.LimitMarks
import Hopf.LimitArea

/-!
# Image of a marked torus
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {f g : E → E} {s t c : ℝ} {p : E} {m : Vec}

/-- The image of an entire torus and its intersection with the multiple-plane
locus. Both component signs of the diagonal are allowed. -/
theorem Pulls.marked_torus (e : Pulls (metric s) (metric t) c f)
    (h : Change f g) (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    (hm : dot m m = 1) (hp : p ∈ torus m) :
    ∃ n, dot n n = 1 ∧ f p ∈ torus n ∧ f '' torus m = torus n ∧
      f '' {q | q ∈ torus m ∧ Diagonal q} = {q | q ∈ torus n ∧ Diagonal q} := by
  obtain ⟨n,hn,ha,h₁,h₂⟩ := e.axes h hs ht hc hp.1 hm hp.2
  have hq : f p ∈ torus n := ⟨h.map hp.1,ha⟩
  have hd := e.scales h hs.le ht.le hc
  have img : f '' torus m = torus n := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨a,b,rfl⟩ := torus_cover hm hp hz
      obtain ⟨d,k,hv⟩ := h₁ a b
      have line := hd.lines h hs.le ht.le hp.1 hp.2 ha hv
      rw [show f (angularLine p m a b 1) = _ from congrFun line 1]
      exact angular_valid hq.1 hq.2 _ _ _
    · intro hz
      obtain ⟨d,k,rfl⟩ := torus_cover hn hq hz
      obtain ⟨a,b,hv⟩ := h₂ d k
      exact ⟨_,angular_valid hp.1 hp.2 a b 1,
        congrFun (hd.lines h hs.le ht.le hp.1 hp.2 ha hv) 1⟩
  refine ⟨n,hn,hq,img,?_⟩
  ext q
  constructor
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    exact ⟨img ▸ mem_image_of_mem f hz, e.diagonal h hs ht hc hz.1 hz'⟩
  · rintro ⟨hz,hz'⟩
    obtain ⟨z,hmz,rfl⟩ := img.symm ▸ hz
    have hx := (e.swap h hc).diagonal h.swap ht hs (inv_pos.mpr hc) (h.map hmz.1) hz'
    rw [h.left hmz.1] at hx
    exact ⟨z,⟨hmz,hx⟩,rfl⟩

/-- The primitive period test fixes the scale of the unscaled backgrounds
and preserves the marked ratio for arbitrary normalizations. -/
theorem Pulls.invariant (e : Pulls (metric s) (metric t) c f)
    (h : Change f g) (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    (hm : dot m m = 1) (hp : p ∈ torus m) (hd : Diagonal p) :
    ∃ n, dot n n = 1 ∧ f p ∈ torus n ∧ f '' torus m = torus n ∧
      f '' {q | q ∈ torus m ∧ Diagonal q} = {q | q ∈ torus n ∧ Diagonal q} ∧
      c = 1 ∧ ∀ α β : ℝ, 0 < α → 0 < β →
        markedRatio (α • metric s) p m = markedRatio (β • metric t) (f p) n := by
  obtain ⟨n,hn,hq,hT,hD⟩ := e.marked_torus h hs ht hc hm hp
  obtain ⟨hk,he⟩ := (e.scales h hs.le ht.le hc).parameter_at h hs ht hc hp.1 hm hp.2 hd
  exact ⟨n,hn,hq,hT,hD,hk,fun _ _ ha hb ↦
    (marked_ratio_eq_iff hs.le ht.le ha hb hp.1 hm hp.2 hq.1 hn hq.2).mpr he⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
