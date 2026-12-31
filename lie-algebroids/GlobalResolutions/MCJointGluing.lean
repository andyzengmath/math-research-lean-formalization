module

public import GlobalResolutions.MCJoint

@[expose] public section

/-!
# Descent of smooth base families on parameter sets
-/

open Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}
    {ι : Type*} (W : ι → Set X) (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)

include ho hc in
theorem Joint.of_cover {σ : P → ↥(ordered p) → N}
    (h : ∀ i, Joint I (fun y : ↥(P ∩ W i) => σ ⟨y.val, y.property.1⟩)) :
    Joint I σ := by
  intro x t
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
  obtain ⟨V, g, hV, hv, hg, he⟩ := h i ⟨x.val, x.property, hi⟩ t
  exact ⟨V ∩ Prod.fst ⁻¹' W i, g, hV.inter ((ho i).preimage continuous_fst), ⟨hv, hi⟩,
    hg.mono inter_subset_left, fun y s hy => he ⟨y.val, y.property, hy.2⟩ s hy.1⟩

include ho hc in
/-- The choice of a patch is made at a point of the parameter set, even
when the domain or the target of the base map is empty. -/
theorem Joint.gluing (σ : ∀ i, ↥(P ∩ W i) → ↥(ordered p) → N)
    (hs : ∀ i, Joint I (σ i))
    (he : ∀ i j x (hx : x ∈ P) (hi : x ∈ W i) (hj : x ∈ W j),
      σ i ⟨x, hx, hi⟩ = σ j ⟨x, hx, hj⟩) :
    ∃! τ : P → ↥(ordered p) → N, Joint I τ ∧
      ∀ i, (fun y : ↥(P ∩ W i) => τ ⟨y.val, y.property.1⟩) = σ i := by
  choose index mem using fun x : P => mem_iUnion.mp (hc x.property)
  let τ : P → ↥(ordered p) → N := fun x => σ (index x) ⟨x.val, x.property, mem x⟩
  have eq (i) : (fun y : ↥(P ∩ W i) => τ ⟨y.val, y.property.1⟩) = σ i :=
    funext fun y => he _ i _ y.property.1 (mem ⟨y.val, y.property.1⟩) y.property.2
  refine ⟨τ, ⟨Joint.of_cover W ho hc ?_, eq⟩, fun υ hu => funext fun x => ?_⟩
  · intro i
    rw [eq i]
    exact hs i
  · exact congrFun (hu.2 (index x)) ⟨x.val, x.property, mem x⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
