import Hopf.ProfileAtlas

/-!
# A single normal tube over the compact space of anchors
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

variable {L : Lifts} {b : ℝ}

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {z : X → Anchor} {v : X → Four} {t : X → ℝ}

theorem NormalDirections.shift_smooth (h : NormalDirections L)
    (hz : ContDiffAt ℝ ∞ z x) (hv : ContDiffAt ℝ ∞ v x) (ha : z x ∈ anchors)
    (hu : usable (origin (z x)) (L (z x) (v x))) :
    ContDiffAt ℝ ∞ (fun p ↦ shifted (z p) (L (z p) (v p))) x :=
  smooth_displace ((origin_smooth _).comp _ hz)
    (((h.smooth _ ha).comp _ hz).clm_apply hv) hu.1

theorem NormalDirections.twice_smooth (h : NormalDirections L)
    (hz : ContDiffAt ℝ ∞ z x) (hv : ContDiffAt ℝ ∞ v x) (ht : ContDiffAt ℝ ∞ t x)
    (ha : z x ∈ anchors) (hu : usable (origin (z x)) (L (z x) (v x)))
    (hm : Admissible (t x) 0) :
    ContDiffAt ℝ ∞ (fun p ↦ twice (t p) (shifted (z p) (L (z p) (v p)))) x := by
  have hs := h.shift_smooth hz hv ha hu
  obtain ⟨y,hy⟩ := actual_frame ha hu
  have hp : unitSphereProduct (shifted (z x) (L (z x) (v x))).1 := by rw [hy]; exact y.hp
  exact contDiffAt_const.mul (smooth_sectionValue ht contDiffAt_const hs.fst
    hs.snd.fst hs.snd.snd hm hp hu.2)

end

theorem open_patch (b : ℝ) (c : AxisBundle) :
    IsOpen (c.patch (fun _ ↦ window b)) := by
  have h : IsOpen {p : (Four × ℝ) × Four | p.1.1 ∈ c.base.target} :=
    c.base.open_target.preimage continuous_fst.fst
  have e : c.patch (fun _ ↦ window b) =
      {p | p.1.1 ∈ c.base.target ∧ |p.1.2| < b ∧ ‖p.2‖ < b} := by
    ext p
    simp [Tube.BundleChart.patch,window]
  rw [e]
  exact h.inter ((isOpen_lt continuous_fst.snd.abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const))

theorem NormalDirections.chart (h : NormalDirections L) (hb : Window L b)
    (c : AxisBundle) (hc : c ∈ axisCharts) (p : (Four × ℝ) × Four)
    (hp : p ∈ c.patch (fun _ ↦ window b)) :
    ContDiffAt ℝ ∞ (c.value (family L)) p := by
  obtain ⟨e,he,rfl⟩ := hc
  change p.1.1 ∈ e.target ∧ |p.1.2| < b ∧ ‖p.2‖ < b at hp
  let z := e.symm p.1.1
  have hs := (he.1 p.1.1 hp.1).comp p
    (f := fun q : (Four × ℝ) × Four ↦ q.1.1) contDiffAt_fst.fst
  exact h.twice_smooth hs contDiffAt_snd contDiffAt_fst.snd z.property
    (hb.valid z p.2 hp.2.2) (hb.metric _ hp.2.1)

/-- Data of Lemma 2.2 obtained from the metric on the actual normal family. -/
def data (h : NormalDirections L) (hb : Window L b) :
    Tube.TubeData Four Four (fun _ : Axes ↦ Four) (family L) where
  charts := axisCharts
  cover := axis_cover
  domain := fun _ ↦ window b
  center := fun _ ↦ ⟨by simpa using hb.size, by simpa using hb.size⟩
  isOpen := fun c _ ↦ open_patch b c
  smooth := h.chart hb
  zero := by
    intro z
    change twice 0 (shifted z.val (normalMap L z 0)) = 0
    rw [(h.vertical z).at_center]
    change 2 * sec 0 0 (center z.val z.property) = 0
    rw [(background_zero_iff_torus _).mpr (center_flat z.property),mul_zero]
  nonneg := by
    intro z v hv
    obtain ⟨y,hy⟩ := actual_frame z.property (hb.valid z v hv.2)
    change 0 ≤ twice 0 (shifted z.val (L z.val v))
    rw [hy]
    exact mul_nonneg (by norm_num) (background_nonneg y)
  positive := by
    intro z
    change Tube.PosHess (fun v ↦ twice 0 (shifted z.val (normalMap L z v))) 0
    rw [initial_function]
    exact (h.vertical z).positive

theorem presentation (h : NormalDirections L) (hb : Window L b) :
    Presentation (data h hb) :=
  ⟨h.vertical, fun z v hv ↦ actual_frame z.property (hb.valid z v hv.2)⟩

end Hopf.Ambient.Reduction
