module

public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Boundaries of the homotopy-coherent nerve

Every nonempty subset of a finite linear order is a monotone retract. Thus
a boundary is determined by its restrictions to nonsurjective self-maps.
This description lets us work on the same ordered set for all the faces.
-/

open CategoryTheory CategoryTheory.SimplicialThickening
open scoped Simplicial

namespace GlobalResolutions.Coherent

universe v u

variable {J : Type v} [LinearOrder J] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Floor in the subset, using its least element below the first point. -/
theorem retract_exists [Finite J] (S : Set J) (hne : S.Nonempty) :
    ∃ r : J →o J, (∀ i, r i ∈ S) ∧ ∀ i ∈ S, r i = i := by
  classical
  let t := S.toFinite.toFinset
  have mem : ∀ i, i ∈ t ↔ i ∈ S := by simp [t]
  have ht : t.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, (mem i).mpr hi⟩
  let low := t.min' ht
  let s (i : J) := insert low (t.filter (· ≤ i))
  have hs (i : J) : (s i).Nonempty := Finset.insert_nonempty _ _
  let r (i : J) := (s i).max' (hs i)
  have hr (i : J) : r i ∈ s i := Finset.max'_mem _ _
  have mono : Monotone r := by
    intro i j h
    have sub : s i ⊆ s j := by
      apply Finset.insert_subset_insert
      intro a ha
      obtain ⟨hat, hai⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hat, hai.trans h⟩
    exact Finset.le_max' _ _ (sub (hr i))
  refine ⟨⟨r, mono⟩, ?_, ?_⟩
  · intro i
    change r i ∈ S
    apply (mem _).mp
    rcases Finset.mem_insert.mp (hr i) with e | e
    · exact e.symm ▸ t.min'_mem ht
    · exact (Finset.mem_filter.mp e).1
  · intro i hi
    change r i = i
    have hi' := (mem i).mpr hi
    apply le_antisymm
    · rcases Finset.mem_insert.mp (hr i) with e | e
      · rw [e]
        exact t.min'_le _ hi'
      · exact (Finset.mem_filter.mp e).2
    · have h : i ∈ s i := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi', le_rfl⟩)
      exact Finset.le_max' _ _ h

/-- All possibly degenerate proper faces, indexed by self-maps of the vertex order. -/
structure Faces (J : Type v) [LinearOrder J] (C : Type u) [Category.{v} C]
    [SimplicialCategory C] where
  face : ∀ a : J →o J, ¬Function.Surjective a → EnrichedFunctor SSet (SimplicialThickening J) C
  natural : ∀ a ha (b : J →o J),
    face (a.comp b) (fun h => ha (Function.Surjective.of_comp h)) =
      (functor b).comp SSet (face a ha)

variable [Nontrivial J]

theorem const_proper (i : J) : ¬Function.Surjective (OrderHom.const J i) := by
  obtain ⟨j, hj⟩ := exists_ne i
  intro h
  obtain ⟨_, e⟩ := h j
  exact hj e.symm

/-- The object at a vertex read from its constant simplex. -/
def Faces.label (B : Faces J C) (i : J) : C :=
  (B.face (OrderHom.const J i) (const_proper i)).obj (.mk i)

theorem Faces.vertex (B : Faces J C) (a : J →o J) (ha : ¬Function.Surjective a) (i : J) :
    (B.face a ha).obj (.mk i) = B.label (a i) := by
  exact congrArg (fun F => F.obj (.mk (a i))) (B.natural a ha (OrderHom.const J i)).symm

end GlobalResolutions.Coherent
