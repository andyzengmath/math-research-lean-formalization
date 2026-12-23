import Hopf.CheegerCoordinates
import Hopf.CheegerTopology
import Hopf.CheegerOverlap

/-!
# The local normalized charts on the plane bundle

The frame quotient is compact and second countable. The local homeomorphisms
also separate points since any two planes share a probe. Their changes
of coordinates are the smooth normalizations on chart overlaps.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {L : Probe} {P : Plane}

theorem domain_open (L : Probe) : IsOpen (domain L) := by
  have e : plane ⁻¹' domain L = {x | minor L (columns x) ≠ 0} :=
    Set.ext fun x ↦ plane_domain L x
  change IsOpen (plane ⁻¹' domain L)
  rw [e]
  exact isOpen_ne_fun ((minor_smooth L).continuous.comp columns_continuous) continuous_const

theorem coordinates_continuous (h : P ∈ domain L) : ContinuousAt (coordinates L) P := by
  obtain ⟨x, rfl⟩ := plane_surjective P
  have eq : (coordinates L ∘ plane) =ᶠ[𝓝 x] normalize L ∘ columns := by
    filter_upwards [plane_continuous.continuousAt.eventually ((domain_open L).eventually_mem h)]
      with y hy using coordinates_frame hy
  have hc : ContinuousAt (coordinates L ∘ plane) x :=
    ((normalize_smooth ((plane_domain L x).mp h)).continuousAt.comp
      columns_continuous.continuousAt).congr eq.symm
  change Tendsto (coordinates L) (𝓝 (plane x)) _
  rw [← plane_open.map_nhds_eq (plane_continuous.continuousAt (x := x)),
    Tendsto, Filter.map_map]
  exact hc

/-- Each open chart domain is homeomorphic to its regular level in the column space. -/
def chartHomeo (L : Probe) : domain L ≃ₜ slice L where
  toFun x := ⟨coordinates L x.val, coordinates_mem x.property⟩
  invFun q := ⟨plane (inSlice q.property),
    center_domain ((mem_slice L (inSlice q.property)).mp q.property)⟩
  left_inv x := Subtype.ext (coordinates_recover x.property)
  right_inv q := Subtype.ext (coordinates_center ((mem_slice L (inSlice q.property)).mp q.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    exact fun x ↦ (coordinates_continuous x.property).comp continuous_subtypeVal.continuousAt
  continuous_invFun := by
    have e : Continuous (fun q : slice L ↦ inSlice q.property) :=
      continuous_induced_rng.mpr continuous_subtypeVal
    exact (plane_continuous.comp e).subtype_mk _

private theorem chart_preimage_open (L : Probe) {U : Set Columns} (hU : IsOpen U) :
    IsOpen (domain L ∩ coordinates L ⁻¹' U) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact inter_mem ((domain_open L).mem_nhds hx.1)
    ((coordinates_continuous hx.1).preimage_mem_nhds (hU.mem_nhds hx.2))

instance : T2Space Plane := by
  rw [t2Space_iff]
  intro P Q ne
  obtain ⟨L, hp, hq⟩ := common_probe (representative P) (representative Q)
  have e : coordinates L P ≠ coordinates L Q := fun h ↦ ne (coordinates_inj L hp hq h)
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation e
  refine ⟨_, _, chart_preimage_open L hU, chart_preimage_open L hV, ⟨hp,hu⟩, ⟨hq,hv⟩, ?_⟩
  exact Set.disjoint_left.mpr fun _ ha hb ↦ Set.disjoint_left.mp hd ha.2 hb.2

instance : CompactSpace Plane := ⟨plane_compact⟩

/-- A chart representative of the curvature extends smoothly to the ambient columns. -/
def chartCurvature (t : ℝ) (q : Columns) : ℝ := 2 * value t q.1 q.2.1 q.2.2

theorem chartCurvature_eq {t : ℝ} (ht : 0 ≤ t) (h : P ∈ domain L) :
    chartCurvature t (coordinates L P) = curvature t P := by
  obtain ⟨x,rfl,hx,_⟩ := coordinates_spec h
  rw [coordinates_center hx, curvature_plane ht]
  rfl

theorem chartCurvature_smooth {t : ℝ} (ht : 0 ≤ t) {q : Columns} (h : q ∈ slice L) :
    ContDiffAt ℝ ∞ (chartCurvature t) q :=
  contDiffAt_const.mul (smooth_value contDiffAt_const contDiffAt_fst
    contDiffAt_snd.fst contDiffAt_snd.snd ht (rows_independent h.2))

theorem curvature_continuous {t : ℝ} (ht : 0 ≤ t) : Continuous (curvature t) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  obtain ⟨L,hL⟩ := domain_cover P
  have hc := (chartCurvature_smooth ht (coordinates_mem hL)).continuousAt.comp
    (coordinates_continuous hL)
  apply hc.congr
  filter_upwards [(domain_open L).eventually_mem hL] with Q hQ using chartCurvature_eq ht hQ

end Hopf.Ambient.Cheeger.Parametric
