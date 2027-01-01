module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Topology of the total space of a fibre bundle

The total space of a fibre bundle is a Hausdorff space if the base and the fibre are Hausdorff
spaces, and it is `σ`-compact if the base is `σ`-compact and locally compact and the fibre is
`σ`-compact. So there are smooth partitions of unity on the total space of a vector bundle of finite
rank over a finite-dimensional `σ`-compact Hausdorff manifold.
-/

@[expose] public section

open Bundle Set Topology

namespace Resolution

variable {S F : Type} [TopologicalSpace S] [TopologicalSpace F] {W : S → Type}
  [TopologicalSpace (TotalSpace F W)] [∀ s, TopologicalSpace (W s)] [FiberBundle F W]

theorem t2Space_totalSpace [T2Space S] [T2Space F] : T2Space (TotalSpace F W) := by
  refine ⟨fun x y ne ↦ ?_⟩
  by_cases h : x.proj = y.proj
  · -- two points of the same fibre are separated in a trivialization
    let e := trivializationAt F W x.proj
    have hx : x ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt F W x.proj)
    have hy : y ∈ e.source := e.mem_source.mpr (h ▸ mem_baseSet_trivializationAt F W x.proj)
    obtain ⟨u, v, hu, hv, xu, yv, disjoint⟩ := t2_separation fun eq ↦ ne (e.injOn hx hy eq)
    exact ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hu,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hv, ⟨hx, xu⟩, ⟨hy, yv⟩,
      (disjoint.preimage e).mono inter_subset_right inter_subset_right⟩
  · obtain ⟨u, v, hu, hv, xu, yv, disjoint⟩ := t2_separation h
    have continuous := FiberBundle.continuous_proj F W
    exact ⟨_, _, hu.preimage continuous, hv.preimage continuous, xu, yv, disjoint.preimage _⟩

theorem sigmaCompactSpace_totalSpace [SigmaCompactSpace S] [LocallyCompactSpace S]
    [SigmaCompactSpace F] : SigmaCompactSpace (TotalSpace F W) := by
  -- the parts of the bundle over small compact sets are `σ`-compact
  choose K compact nhds sub using fun s : S ↦ exists_compact_subset
    (trivializationAt F W s).open_baseSet (mem_baseSet_trivializationAt F W s)
  obtain ⟨T, countable, cover⟩ := countable_cover_nhds_of_sigmaCompact fun s ↦
    mem_interior_iff_mem_nhds.mp (nhds s)
  refine isSigmaCompact_univ_iff.mp ?_
  have total : (univ : Set (TotalSpace F W)) = ⋃ s ∈ T, ⋃ n : ℕ,
      (trivializationAt F W s).toOpenPartialHomeomorph.symm '' (K s ×ˢ compactCovering F n) := by
    refine (eq_univ_of_forall fun x ↦ ?_).symm
    obtain ⟨s, hs, mem⟩ := mem_iUnion₂.mp (cover ▸ mem_univ x.proj : x.proj ∈ ⋃ s ∈ T, K s)
    have hx : x ∈ (trivializationAt F W s).source :=
      (trivializationAt F W s).mem_source.mpr (sub s mem)
    obtain ⟨n, hn⟩ := mem_iUnion.mp
      (iUnion_compactCovering F ▸ mem_univ (trivializationAt F W s x).2)
    refine mem_iUnion₂.mpr ⟨s, hs, mem_iUnion.mpr ⟨n, trivializationAt F W s x, ⟨?_, hn⟩, ?_⟩⟩
    · rwa [(trivializationAt F W s).coe_fst hx]
    · exact (trivializationAt F W s).toOpenPartialHomeomorph.left_inv hx
  rw [total]
  refine isSigmaCompact_biUnion countable fun s _ ↦ isSigmaCompact_iUnion_of_isCompact _ fun n ↦ ?_
  refine ((compact s).prod (isCompact_compactCovering F n)).image_of_continuousOn
    ((trivializationAt F W s).toOpenPartialHomeomorph.continuousOn_symm.mono fun p hp ↦ ?_)
  exact (trivializationAt F W s).mem_target.mpr (sub s hp.1)

end Resolution
