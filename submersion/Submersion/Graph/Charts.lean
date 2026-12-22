module

public import Submersion.Manifold

/-!
# Local retractions around a submersion graph

Keep the fiber coordinate of x and replace its base coordinate
by the chart coordinate of y. Where this point lies in the
source chart image, the inverse chart produces the required lift.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Graph

open scoped Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E → F} {x : E}
  (h : Manifold.IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p x)

def replaceBase (z : F × E) :=
  h.equiv.symm (h.codChart z.1, (h.equiv (h.domChart z.2)).2)

def lift (z : F × E) := h.domChart.symm (replaceBase h z)

def region := interior {z : F × E | z.1 ∈ h.codChart.source ∧ z.2 ∈ h.domChart.source ∧
  replaceBase h z ∈ h.domChart.target}

theorem formula {u : E} (hu : u ∈ h.domChart.source) :
    (h.equiv (h.domChart u)).1 = h.codChart (p u) := by
  let c := h.domChart.extend 𝓘(ℝ, E)
  have hu' : u ∈ c.source := by simpa [c] using hu
  have eq := h.writtenInCharts (c.map_source hu')
  change h.codChart (p (c.symm (c u))) = (h.equiv (h.domChart u)).1 at eq
  rw [c.left_inv hu'] at eq
  exact eq.symm

theorem replace_on_graph {u : E} (hu : u ∈ h.domChart.source) :
    replaceBase h (p u,u) = h.domChart u := by
  unfold replaceBase
  dsimp only
  rw [← formula h hu, Prod.mk.eta, h.equiv.symm_apply_apply]

theorem lift_graph {u : E} (hz : (p u,u) ∈ region h) : lift h (p u,u) = u := by
  have hu : u ∈ h.domChart.source := (interior_subset hz).2.1
  rw [lift, replace_on_graph h hu, h.domChart.left_inv hu]

theorem over_point {z : F × E} (hz : z ∈ region h) : p (lift h z) = z.1 := by
  obtain ⟨hy,_,ht⟩ := interior_subset hz
  have hu : lift h z ∈ h.domChart.source := h.domChart.map_target ht
  apply h.codChart.injOn (h.source_subset_preimage_source hu) hy
  rw [← formula h hu, lift, h.domChart.right_inv ht, replaceBase, h.equiv.apply_symm_apply]

theorem smooth_replace {z : F × E} (hy : z.1 ∈ h.codChart.source)
    (hu : z.2 ∈ h.domChart.source) : ContDiffAt ℝ ∞ (replaceBase h) z := by
  have a := (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hy).contDiffAt
  have b := (contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hu).contDiffAt
  exact h.equiv.symm.contDiff.contDiffAt.comp z ((a.comp z contDiffAt_fst).prodMk
    (h.equiv.contDiff.contDiffAt.comp z (b.comp z contDiffAt_snd)).snd)

theorem mem_region : (p x,x) ∈ region h := by
  have a := h.mem_codChart_source
  have b := h.mem_domChart_source
  have c : replaceBase h (p x,x) ∈ h.domChart.target := by
    rw [replace_on_graph h b]
    exact h.domChart.map_source b
  have t := (smooth_replace h (z := (p x,x)) a b).continuousAt
  rw [region, mem_interior_iff_mem_nhds]
  exact inter_mem (continuousAt_fst.preimage_mem_nhds (h.codChart.open_source.mem_nhds a))
    (inter_mem (continuousAt_snd.preimage_mem_nhds (h.domChart.open_source.mem_nhds b))
      (t.preimage_mem_nhds (h.domChart.open_target.mem_nhds c)))

theorem smooth_lift {z : F × E} (hz : z ∈ region h) : ContDiffAt ℝ ∞ (lift h) z := by
  obtain ⟨hy,hu,ht⟩ := interior_subset hz
  exact (contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas ht).contDiffAt.comp z
    (smooth_replace h hy hu)

end Submersion.Graph
