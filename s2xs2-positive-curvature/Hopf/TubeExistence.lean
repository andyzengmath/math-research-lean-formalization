import Hopf.TubeControl
import Hopf.TubeImplicit

/-!
# Critical points over the compact zero section
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}

namespace TubeData

variable {r : ℝ}

theorem center_root (A : TubeData B V E F) (hr : 0 < r) (z : Z) :
    RootIn r (F z 0) 0 := by
  obtain ⟨c,hc,hz⟩ := A.cover z
  have h : RootIn r (fun w ↦ c.value F ((c.base z,0),w)) 0 :=
    ⟨by simpa using hr, (chart_min hc (c.base.map_source hz)).fderiv_eq_zero⟩
  have e := BundleChart.root h
  rw [map_zero] at e
  exact (congrArg (fun y ↦ RootIn r (F y 0) 0) (c.base.left_inv hz)).mp e

variable [CompleteSpace B] [FiniteDimensional ℝ V]

theorem chart_roots (hc : c ∈ A.charts) {x : B} (hx : x ∈ c.base.target) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ t : ℝ, |t| < d →
      ∃ w, RootIn r (F (c.base.symm y) t) w := by
  have h : RootIn r (fun w ↦ c.value F ((x,0),w)) 0 :=
    ⟨by simpa using hr, (chart_min hc hx).fderiv_eq_zero⟩
  have hf := A.smooth c hc _ (A.patch_center hx)
  obtain ⟨s,_,_,hs⟩ := implicit_root hf (chart_pos hc hx) h
  obtain ⟨d,hd,e⟩ := prod_radius hs
  refine ⟨d,hd,?_⟩
  filter_upwards [e] with y hy
  intro t ht
  have hv : RootIn r (fun w ↦ c.value F ((y,t),w)) (s (y,t)) :=
    hy t (by simpa using ht)
  exact ⟨_,BundleChart.root hv⟩

variable [CompactSpace Z]

theorem uniform_roots (A : TubeData B V E F) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ z, ∀ t : ℝ, |t| < d → ∃ w, RootIn r (F z t) w := by
  let P := fun (d : ℝ) (z : Z) ↦ ∀ t : ℝ, |t| < d → ∃ w, RootIn r (F z t) w
  suffices ∃ d : ℝ, 0 < d ∧ ∀ z ∈ (Set.univ : Set Z), P d z by simpa [P] using this
  apply compact_radius isCompact_univ
  · exact fun _ h H t ht ↦ H t (ht.trans_le h)
  intro z _
  obtain ⟨c,hc,hz⟩ := A.cover z
  obtain ⟨d,hd,he⟩ := chart_roots hc (c.base.map_source hz) hr
  refine ⟨d,hd,?_⟩
  filter_upwards [(c.base.continuousAt hz).eventually he, c.base.open_source.eventually_mem hz]
    with y hy hm
  rw [c.base.left_inv hm] at hy
  exact hy

end TubeData

end Hopf.Tube
