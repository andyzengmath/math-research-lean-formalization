import Hopf.ProfileSmooth

/-!
# Normal disk charts with a smooth inverse in probe coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Cheeger.Parametric

/-- A smooth inverse given in ambient columns of a normalized plane chart. -/
def Recovered (f : Parameters → Plane) (a : Parameters) (l : Probe)
    (R : Columns → Parameters) : Prop :=
  f a ∈ domain l ∧ Tube.SmoothNear (coordinates l ∘ f) a ∧
    Tube.SmoothNear R (coordinates l (f a)) ∧
    (∀ᶠ q in 𝓝 a, R (coordinates l (f q)) = q) ∧
    ∀ᶠ P in 𝓝 (f a), f (R (coordinates l P)) = P

theorem recovered_near {f : Parameters → Plane} {a : Parameters} {l : Probe}
    {R : Columns → Parameters} (hc : ContinuousAt f a) (h : Recovered f a l R) :
    ∀ᶠ q in 𝓝 a, Recovered f q l R := by
  obtain ⟨h₀,hs,hr,h₁,h₂⟩ := h
  have hh := hs.self_of_nhds.continuousAt
  exact (hc.eventually ((domain_open l).eventually_mem h₀)).and
    (hs.eventually_nhds.and ((hh.eventually hr.eventually_nhds).and
      (h₁.eventually_nhds.and (hc.eventually h₂.eventually_nhds))))

def ChartAt {L : Lifts} {b : ℝ} (hb : Window L b) (p : Points) : Prop :=
  ∃ e : OpenPartialHomeomorph Axes Four, AxisChart e ∧ p.1 ∈ e.source ∧
    ∃ l R, Recovered (project hb ∘ locate e) (e p.1,p.2) l R

variable {L : Lifts} {b : ℝ}

theorem chart_near {hb : Window L b} (h : NormalDirections L) {z : Axes}
    (hp : ChartAt hb (z,0)) : ∀ᶠ p in 𝓝 (z,(0 : Four)), ChartAt hb p := by
  obtain ⟨e,he,hz,l,R,hr⟩ := hp
  have hc : ContinuousAt (fun p : Points ↦ (e p.1,p.2)) (z,0) :=
    ((e.continuousAt hz).comp continuousAt_fst).prodMk continuousAt_snd
  have ht := recovered_near (local_continuous h hb (e.map_source hz)) hr
  filter_upwards [hc.eventually ht, continuousAt_fst.eventually
    (e.open_source.eventually_mem hz)] with p h₁ h₂
  exact ⟨e,he,h₂,l,R,h₁⟩

theorem chart_radius {hb : Window L b} (h : NormalDirections L) (hz : ∀ z, ChartAt hb (z,0)) :
    ∃ w : ℝ, 0 < w ∧ ∀ p : Points, ‖p.2‖ < w → ChartAt hb p := by
  let : CompactSpace Axes := axes_compact
  obtain ⟨w,hw,hs⟩ := Tube.compact_radius (K := Set.univ) isCompact_univ
    (P := fun r z ↦ ∀ v : Four, ‖v‖ < r → ChartAt hb (z,v))
    (fun _ hsr H v hv ↦ H v (hv.trans_le hsr))
    (fun z _ ↦ Tube.prod_radius (chart_near h (hz z)))
  exact ⟨w,hw,fun p ↦ hs p.1 (Set.mem_univ p.1) p.2⟩

end Hopf.Ambient.Reduction
