import Hopf.ProfileCoordinates
import Hopf.ProfileTube
import Hopf.RemarkQuadratic

/-!
# Smooth functions on the plane bundle and its normal tube
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Tube Cheeger Deformation Slope
open Cheeger.Parametric

abbrev Path := Plane → ℝ → ℝ

/-- Local differentiability in frame columns. The extension can be arbitrary elsewhere. -/
def Smooth (K : Path) (b : ℝ) : Prop :=
  ∀ (x : Frame ℝ) (t : ℝ), |t| < b →
    ∃ g : Columns × ℝ → ℝ, ContDiffAt ℝ ∞ g (columns x,t) ∧
      ∀ (y : Frame ℝ) (s : ℝ), g (columns y,s) = K (plane y) s

variable {b t : ℝ} {K H : Path}

theorem Smooth.slice (h : Smooth K b) (ht : |t| < b) (x : Frame ℝ) :
    ∃ G : Columns → ℝ, ContDiffAt ℝ ∞ G (columns x) ∧
      ∀ y : Frame ℝ, G (columns y) = K (plane y) t := by
  obtain ⟨g,hg,he⟩ := h x t ht
  exact ⟨fun q ↦ g (q,t),hg.comp (columns x) (f := fun q ↦ (q,t))
    (contDiffAt_id.prodMk contDiffAt_const),fun y ↦ he y t⟩

theorem Smooth.mul (h : Smooth K b) (h' : Smooth H b) :
    Smooth (fun P t ↦ K P t * H P t) b := by
  intro x t ht
  obtain ⟨f,hf,ef⟩ := h x t ht
  obtain ⟨g,hg,eg⟩ := h' x t ht
  exact ⟨fun p ↦ f p * g p,hf.mul hg,fun y s ↦ congrArg₂ (· * ·) (ef y s) (eg y s)⟩

attribute [local irreducible] plane coordinates

theorem Smooth.continuous (h : Smooth K b) (ht : |t| < b) (P : Plane) :
    ContinuousAt (fun q : Plane × ℝ ↦ K q.1 q.2) (P,t) := by
  obtain ⟨l,hl⟩ := domain_cover P
  obtain ⟨x,_,_,hx⟩ := coordinates_spec hl
  obtain ⟨g,hg,he⟩ := h x t ht
  rw [hx] at hg
  have hc : ContinuousAt (fun q : Plane × ℝ ↦ (coordinates l q.1,q.2)) (P,t) :=
    ((coordinates_continuous hl).comp continuousAt_fst).prodMk continuousAt_snd
  let ψ (q : Plane × ℝ) := (coordinates l q.1,q.2)
  have hh : ContinuousAt (g ∘ ψ) (P,t) := hg.continuousAt.comp (f := ψ) (x := (P,t)) hc
  apply hh.congr
  filter_upwards [continuousAt_fst.eventually ((domain_open l).eventually_mem hl)] with q hq
  obtain ⟨y,hy,_,eq⟩ := coordinates_spec hq
  change g (coordinates l q.1,q.2) = K q.1 q.2
  rw [← eq,he,hy]

def normal (hb : Window directions b) (K : Path) : Family (fun _ : Axes ↦ Four) :=
  fun z t v ↦ K (project hb (z,v)) t

theorem Smooth.chart (h : Smooth K b) (hb : Window directions b)
    (c : AxisBundle) (hc : c ∈ axisCharts) (p : (Four × ℝ) × Four)
    (hp : p ∈ c.patch (fun _ ↦ window b)) :
    ContDiffAt ℝ ∞ (c.value (normal hb K)) p := by
  obtain ⟨e,he,rfl⟩ := hc
  change p.1.1 ∈ e.target ∧ |p.1.2| < b ∧ ‖p.2‖ < b at hp
  let z (q : (Four × ℝ) × Four) := e.symm q.1.1
  let x (q : (Four × ℝ) × Four) := normalFrame hb (z q,q.2)
  have hs := (he.1 p.1.1 hp.1).comp p
    (f := fun q : (Four × ℝ) × Four ↦ q.1.1) contDiffAt_fst.fst
  have hu := directions_normal.shift_smooth hs contDiffAt_snd (z p).property
    (hb.valid (z p) p.2 hp.2.2)
  have hx : ContDiffAt ℝ ∞ (fun q ↦ columns (x q)) p := by
    apply hu.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.norm.eventually_lt continuousAt_const hp.2.2] with q hq
    exact frame_eq hb (p := (z q,q.2)) hq
  obtain ⟨g,hg,heq⟩ := h (x p) p.1.2 hp.2.1
  apply (hg.comp p (hx.prodMk contDiffAt_fst.snd)).congr_of_eventuallyEq
  exact Eventually.of_forall fun q ↦ (heq (x q) q.1.2).symm

end Hopf.Ambient.Reduction.Auxiliary
