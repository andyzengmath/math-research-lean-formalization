import Hopf.CheegerPlanes
import Hopf.Normalized

/-!
# The topology of tangent two-planes

Frames carry the topology of their three ambient columns. The quotient from frames
to tangent planes is open, and the compact orthonormal slice covers the quotient.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

open Set TopologicalSpace

scoped instance : TopologicalSpace (Frame ℝ) := TopologicalSpace.induced columns inferInstance

instance : TopologicalSpace Plane := TopologicalSpace.coinduced plane inferInstance

theorem columns_continuous : Continuous columns := continuous_induced_dom

theorem plane_quotient : Topology.IsQuotientMap plane := ⟨⟨rfl⟩, plane_surjective⟩

theorem plane_continuous : Continuous plane := plane_quotient.continuous

theorem base_continuous : Continuous Plane.p :=
  plane_quotient.continuous_iff.mpr columns_continuous.fst

theorem plane_compact : IsCompact (univ : Set Plane) := by
  let frame (z : normalFrames) : Frame ℝ :=
    ⟨z.val.1, z.val.2.1, z.val.2.2, z.property.1, z.property.2.1, z.property.2.2.1,
      normal_frame _ z.property⟩
  have hf : Continuous frame := continuous_induced_rng.mpr continuous_subtypeVal
  have hs : Function.Surjective (plane ∘ frame) := by
    intro P
    obtain ⟨x, rfl⟩ := plane_surjective P
    obtain ⟨a, b, c, ha, hc, hz⟩ := normalize_frame x
    refine ⟨⟨_, hz⟩, plane_eq_iff.mpr ⟨rfl, a, 0, b, c, ?_, ?_, rfl⟩⟩
    · simpa using mul_ne_zero ha hc
    · simp [frame]
  let : CompactSpace normalFrames := isCompact_iff_compactSpace.mp compact_normalFrames
  rw [← hs.range_eq]
  exact isCompact_range (plane_continuous.comp hf)

private def changeBasis (a b c d : ℝ) (hd : a*d - b*c ≠ 0) (x : Frame ℝ) : Frame ℝ where
  p := x.p
  u := a • x.u + b • x.v
  v := c • x.u + d • x.v
  hp := x.hp
  hu := (plane x).tangent _ (Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩)
  hv := (plane x).tangent _ (Submodule.mem_span_pair.mpr ⟨c, d, rfl⟩)
  independent := LinearIndependent.pair_iff.mp
    ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).mpr
      ⟨LinearIndependent.pair_iff.mpr x.independent, sub_ne_zero.mp hd⟩)

private theorem changeBasis_continuous (a b c d : ℝ) (hd : a*d - b*c ≠ 0) :
    Continuous (changeBasis a b c d hd) := by
  apply continuous_induced_rng.mpr
  have hu := columns_continuous.snd.fst
  have hv := columns_continuous.snd.snd
  exact columns_continuous.fst.prodMk (((hu.const_smul a).add (hv.const_smul b)).prodMk
    ((hu.const_smul c).add (hv.const_smul d)))

theorem plane_open : IsOpenMap plane := by
  intro s hs
  change IsOpen (plane ⁻¹' (plane '' s))
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨y, hy, he⟩
  obtain ⟨hp, a, b, c, d, hd, hu, hv⟩ := plane_eq_iff.mp he
  let f := changeBasis a b c d hd
  refine ⟨f ⁻¹' s, ?_, hs.preimage (changeBasis_continuous a b c d hd), ?_⟩
  · intro z hz
    exact ⟨f z, hz, plane_eq_iff.mpr ⟨rfl, a, b, c, d, hd, rfl, rfl⟩⟩
  · have eq : f x = y := Frame.ext hp.symm hu.symm hv.symm
    change f x ∈ s
    rwa [eq]

instance : SecondCountableTopology Plane := by
  let : SecondCountableTopology (Frame ℝ) := secondCountableTopology_induced _ _ columns
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    ⟨plane_surjective, plane_continuous, plane_open⟩

end Hopf.Ambient.Cheeger.Parametric
