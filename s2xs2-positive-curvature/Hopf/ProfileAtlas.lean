import Hopf.ProfileBundle
import Hopf.ProfileIncidence
import Hopf.ProfileLevelChart
import Hopf.EquatorDistance

/-!
# A compact smooth base for the moving normal minimum
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Set

abbrev Axes := ↥anchors

theorem axes_compact : CompactSpace Axes := isCompact_iff_compactSpace.mp compact_anchors

/-- Charts for the incidence equations. The forward map has a smooth ambient extension. -/
def AxisChart (e : OpenPartialHomeomorph Axes Four) : Prop :=
  (∀ y ∈ e.target, ContDiffAt ℝ ∞ (fun x ↦ (e.symm x).val) y) ∧
    ∀ z ∈ e.source, ∃ f : Anchor → Four, Tube.SmoothNear f z.val ∧ ∀ q : Axes, e q = f q.val

theorem axis_chart (z : Axes) :
    ∃ e : OpenPartialHomeomorph Axes Four, z ∈ e.source ∧ AxisChart e := by
  have hd : Module.finrank ℝ Anchor =
      Module.finrank ℝ (ℝ × ℝ × ℝ × ℝ × ℝ) + Module.finrank ℝ Four := by
    norm_num [Anchor, Four, E, V6, V3, Module.finrank_prod]
  exact level_chart z.property incidence_zero (Eventually.of_forall incidence_smooth)
    (incidence_submersion z.property) hd

abbrev AxisBundle := Tube.BundleChart Four Four (fun _ : Axes ↦ Four)

def axisFrame (e : OpenPartialHomeomorph Axes Four) : AxisBundle :=
  ⟨e, fun _ ↦ .refl ℝ _⟩

def axisCharts : Set AxisBundle := {c | ∃ e, AxisChart e ∧ c = axisFrame e}

theorem axis_cover (z : Axes) : ∃ c ∈ axisCharts, z ∈ c.base.source := by
  obtain ⟨e,he,hs⟩ := axis_chart z
  exact ⟨axisFrame e,⟨e,hs,rfl⟩,he⟩

abbrev Lifts := Anchor → Four →L[ℝ] Columns

/-- A frame of representatives in the quotient of all frame tangents by the flat ones. -/
structure NormalDirections (L : Lifts) : Prop where
  smooth : ∀ z ∈ anchors, ContDiffAt ℝ ∞ L z
  transverse : ∀ z, ∀ hz : z ∈ anchors, Transverse hz (L z)

variable {L : Lifts}

def normalMap (L : Lifts) (z : Axes) : Four → Columns := L z.val

def family (L : Lifts) : Tube.Family (fun _ : Axes ↦ Four) := pulled id (normalMap L)

theorem NormalDirections.vertical (h : NormalDirections L) (z : Axes) :
    Vertical z.property (normalMap L z) := by
  refine ⟨(L z.val).contDiff.contDiffAt,map_zero (L z.val),?_⟩
  rw [normalMap, ContinuousLinearMap.fderiv]
  exact h.transverse z.val z.property

def window (b : ℝ) : Set (ℝ × Four) := {p | |p.1| < b ∧ ‖p.2‖ < b}

structure Window (L : Lifts) (b : ℝ) : Prop where
  size : 0 < b
  metric : ∀ t, |t| < b → Admissible t 0
  valid : ∀ z : Axes, ∀ v, ‖v‖ < b → usable (origin z.val) (L z.val v)

theorem NormalDirections.radius (h : NormalDirections L) : ∃ b : ℝ, Window L b := by
  have near (z : Anchor) (hz : z ∈ anchors) :
      ∀ᶠ p : Four × Anchor in 𝓝 (0,z), usable (origin p.2) (L p.2 p.1) := by
    let a : Four × Anchor := (0,z)
    have h₁ : ContDiffAt ℝ ∞ (fun p : Four × Anchor ↦ origin p.2) a :=
      (origin_smooth z).comp a contDiffAt_snd
    have h₂ : ContDiffAt ℝ ∞ (fun p : Four × Anchor ↦ L p.2 p.1) a :=
      ((h.smooth z hz).comp a contDiffAt_snd).clm_apply contDiffAt_fst
    have e : ∀ᶠ q in 𝓝 (origin z,L z 0), usable q.1 q.2 := by
      rw [map_zero]
      exact usable_near (center z hz)
    exact (h₁.prodMk h₂).continuousAt.eventually e
  have all := compact_anchors.eventually_forall_of_forall_eventually
    (P := fun v z ↦ usable (origin z) (L z v)) near
  obtain ⟨a,ha,hu⟩ := Metric.eventually_nhds_iff.mp all
  obtain ⟨d,hd,adm⟩ := admissible_box
  refine ⟨min d a,lt_min hd ha,fun t ht ↦ adm t 0 (lt_min_iff.mp ht).1 ?_,?_⟩
  · simpa using hd
  · exact fun z v hv ↦ hu (y := v) (by simpa using (lt_min_iff.mp hv).2) z.val z.property

end Hopf.Ambient.Reduction
