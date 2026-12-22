module

public import GlobalResolutions.ProperFlags
public import GlobalResolutions.Boundary

@[expose] public section

/-!
# Gluing the prescribed part of a coherent simplex

A proper flag has a prescribed image. A union of two proper flags also
has a prescribed image, by composition. Compatibility of the two rules
uses functoriality on a face. Compatibility of two different cuts uses
a common refinement and enriched associativity.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.SimplicialThickening
open CategoryTheory.Limits HomotopicalAlgebra

noncomputable section

namespace GlobalResolutions.Coherent.Faces

universe v u

variable {J : Type v} [LinearOrder J] [Finite J] [Nontrivial J]
    {C : Type u} [Category.{v} C] [SimplicialCategory C] (B : Faces J C)
    {i j k l : J} {m n : SimplexCategoryᵒᵖ}

/-- The left and right union rules give the same value on a common refinement. -/
private theorem compare_cuts {p : Flag i j m} {q : Flag j l m} {a : Flag i k m}
    {b : Flag k l m} (hp : Small p) (hq : Small q) (ha : Small a) (hb : Small b)
    (hjk : j ≤ k) (e : join p q = join a b) :
    compose (B.value p hp) (B.value q hq) = compose (B.value a ha) (B.value b hb) := by
  obtain ⟨c, rfl, rfl⟩ := refine_join hjk e
  have hc : Small c := hq.of_subset (by rw [support_join]; exact Set.subset_union_left)
  rw [B.value_join c b hq hc hb, B.value_join p c ha hp hc, compose_assoc]

def Prescribes (p : Flag i l m) (x : (sHom (B.label i) (B.label l)).obj m) : Prop :=
  (∃ hp : Small p, x = B.value p hp) ∨
    ∃ (j : J) (a : Flag i j m) (b : Flag j l m) (ha : Small a) (hb : Small b),
      p = join a b ∧ x = compose (B.value a ha) (B.value b hb)

theorem unique {p : Flag i l m} {x y : (sHom (B.label i) (B.label l)).obj m}
    (hx : B.Prescribes p x) (hy : B.Prescribes p y) : x = y := by
  rcases hx with ⟨hp, rfl⟩ | ⟨j, a, b, ha, hb, rfl, rfl⟩
  · rcases hy with ⟨_, rfl⟩ | ⟨k, u, v, hu, hv, rfl, rfl⟩
    · rfl
    · exact B.value_join u v hp hu hv
  · rcases hy with ⟨h, rfl⟩ | ⟨k, u, v, hu, hv, e, rfl⟩
    · exact (B.value_join a b h ha hb).symm
    · rcases le_total j k with h | h
      · exact B.compare_cuts ha hb hu hv h e
      · exact (B.compare_cuts hu hv ha hb h e.symm).symm

theorem respects (θ : m ⟶ n) {p : Flag i l m} {x : (sHom (B.label i) (B.label l)).obj m}
    (hx : B.Prescribes p x) :
    B.Prescribes (reindex θ p) ((sHom _ _).map θ x) := by
  rcases hx with ⟨hp, rfl⟩ | ⟨j, a, b, ha, hb, rfl, rfl⟩
  · exact .inl ⟨hp.of_subset (support_reindex θ p), B.value_map θ p hp⟩
  · refine .inr ⟨j, reindex θ a, reindex θ b, ha.of_subset (support_reindex θ a),
      hb.of_subset (support_reindex θ b), reindex_join _ _ _, ?_⟩
    rw [map_compose, B.value_map, B.value_map]

/-- The union of the face and composition loci inside a thickened hom. -/
def locus (i j : J) : (nerve (Path i j)).Subcomplex where
  obj m := {p | ∃ x, B.Prescribes p x}
  map θ := by
    rintro p ⟨x, hx⟩
    exact ⟨_, B.respects θ hx⟩

theorem specified {p : (B.locus i j : SSet).obj m} : ∃ x, B.Prescribes p.val x :=
  p.property

def partialMap (i j : J) : (B.locus i j : SSet) ⟶ sHom (B.label i) (B.label j) where
  app m := ↾fun p => (B.specified (p := p)).choose
  naturality := by
    intro m n θ
    ext p
    exact B.unique (B.specified (p := (B.locus i j : SSet).map θ p)).choose_spec
      (B.respects θ (B.specified (p := p)).choose_spec)

variable (fill : ∀ A D : C,
    (MorphismProperty.monomorphisms SSet).rlp (terminal.from (sHom A D)))

include fill in
theorem extend (i j : J) :
    ∃ f : nerve (Path i j) ⟶ sHom (B.label i) (B.label j),
      ∀ m (p : Flag i j m) x, B.Prescribes p x → f.app m p = x := by
  let ι := (B.locus i j).ι
  have : HasLiftingProperty ι (terminal.from (sHom (B.label i) (B.label j))) :=
    fill _ _ _ (MorphismProperty.monomorphisms.infer_property ι)
  have sq : CommSq (B.partialMap i j) ι (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨sq.lift, ?_⟩
  intro m p x hx
  let t : (B.locus i j : SSet).obj m := ⟨p, x, hx⟩
  exact congr($(sq.fac_left).app m t).trans (B.unique (B.specified (p := t)).choose_spec hx)

end GlobalResolutions.Coherent.Faces
