module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Gluing coefficient extensions

The open union of the local domains is a smooth manifold. A partition of
unity there can combine the extensions because their values coincide on
the original set, including its corners.
-/

open Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace GlobalResolutions.Kernel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F}

/-- Local ambient extensions along an arbitrary set give a single smooth
extension to an open neighborhood of the set. -/
theorem glue_extensions
    (h : ∀ x ∈ S, ∃ (U : Set E) (g : E → F), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ EqOn f g (S ∩ U)) :
    ∃ (W : Set E) (g : E → F), IsOpen W ∧ S ⊆ W ∧ ContDiffOn ℝ ∞ g W ∧ EqOn f g S := by
  choose U g ho hcenter hg he using fun x : S => h x x.property
  let W : Opens E := ⟨⋃ i : S, U i, isOpen_iUnion ho⟩
  have hSW : S ⊆ (W : Set E) := fun x hx =>
    mem_iUnion_of_mem ⟨x, hx⟩ (hcenter ⟨x, hx⟩)
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let t (x : W) := {y : F | (x : E) ∈ S → y = f x}
  have ht (x : W) : Convex ℝ (t x) := (convex_singleton (f x)).setOfPred_const_imp
  have hlocal (x : W) : ∃ V ∈ 𝓝 x, ∃ u : W → F,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u V ∧ ∀ y ∈ V, u y ∈ t y := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show (x : E) ∈ ⋃ i : S, U i from x.property)
    refine ⟨Subtype.val ⁻¹' U i, ((ho i).preimage continuous_subtypeVal).mem_nhds hi,
      g i ∘ Subtype.val, ?_, ?_⟩
    · exact (hg i).contMDiffOn.comp (contMDiff_subtypeVal (U := W)).contMDiffOn Subset.rfl
    · exact fun y hy hyS => (he i ⟨hyS, hy⟩).symm
  obtain ⟨u, hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤) ht hlocal
  let G : E → F := Function.extend (Subtype.val : W → E) u 0
  have hG (x : W) : G x = u x := Subtype.val_injective.extend_apply _ _ x
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun x : W => G x) := by
    rw [show (fun x : W => G x) = ⇑u from funext hG]
    exact u.contMDiff
  refine ⟨W, G, W.isOpen, hSW, ?_, ?_⟩
  · intro x hx
    exact ((contMDiffAt_subtype_iff (f := G)).mp (hd ⟨x, hx⟩)).contDiffAt.contDiffWithinAt
  · intro x hx
    exact ((hG ⟨x, hSW hx⟩).trans (hu _ hx)).symm

end GlobalResolutions.Kernel
