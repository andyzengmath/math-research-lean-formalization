module

public import GlobalResolutions.FlagGluing
public import GlobalResolutions.NerveBoundary

@[expose] public section

/-!
# A contractible homotopy-coherent nerve

In a nonempty simplicial category whose mapping spaces extend against
monomorphisms, the coherent nerve itself has fillers for all boundaries.
This proves the last simplicial implication in Theorem 5.2 directly for
Mathlib's simplicial nerve. It avoids a general comparison of models for
infinity-categories.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.SimplicialThickening
open CategoryTheory.Limits
open scoped Simplicial

namespace GlobalResolutions.Coherent

universe v u

variable {J : Type v} [LinearOrder J] [Finite J] [Nontrivial J]
    {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Each enriched hom admits extension against every monomorphism. -/
def LocalExtension (C : Type u) [Category.{v} C] [SimplicialCategory C] : Prop :=
  ∀ A D : C, (MorphismProperty.monomorphisms SSet).rlp (terminal.from (sHom A D))

namespace Faces

variable (B : Faces J C)

/-- A composite through an interior vertex consists of two proper flags.
For a cut at an endpoint the identity laws suffice. -/
theorem assemble (h : LocalExtension C) :
    ∃ F : EnrichedFunctor SSet (SimplicialThickening J) C,
      (∀ i, F.obj (.mk i) = B.label i) ∧
      ∀ {i j : J} {m : SimplexCategoryᵒᵖ} (p : Flag i j m) (hp : Small p),
        HEq (evaluate F p) (B.value p hp) := by
  choose f hf using B.extend h
  have old {i j : J} {m : SimplexCategoryᵒᵖ} (p : Flag i j m) (hp : Small p) :
      (f i j).app m p = B.value p hp := hf i j m p _ (.inl ⟨hp, rfl⟩)
  have unit (i : J) (m : SimplexCategoryᵒᵖ) :
      (f i i).app m (idFlag i m) = unitAt (B.label i) m :=
    (old _ (small_id i m)).trans (B.value_id i m)
  have comp {i j k : J} {m : SimplexCategoryᵒᵖ} (p : Flag i j m) (q : Flag j k m) :
      (f i k).app m (join p q) = compose ((f i j).app m p) ((f j k).app m q) := by
    rcases (support_le (support_left p)).2.eq_or_lt with rfl | hij
    · rw [flag_self_eq_id p, id_join, unit, unit_compose]
    rcases (support_le (support_left q)).2.eq_or_lt with rfl | hjk
    · rw [flag_self_eq_id q, join_id, unit, compose_unit]
    have hp : Small p := ⟨k, fun hk => hjk.not_ge (support_le hk).2⟩
    have hq : Small q := ⟨i, fun hi => hij.not_ge (support_le hi).1⟩
    rw [old p hp, old q hq]
    exact hf _ _ _ _ _ (.inr ⟨j, p, q, hp, hq, rfl, rfl⟩)
  let F : EnrichedFunctor SSet (SimplicialThickening J) C :=
    { obj i := B.label i.as
      map i j := f i.as j.as
      map_id i := by
        ext m x
        cases x
        exact unit i.as m
      map_comp i j k := by
        ext m x
        exact comp x.1 x.2 }
  exact ⟨F, fun _ => rfl, fun p hp => heq_of_eq (old p hp)⟩

/-- Agreement on each proper restriction follows by retracting onto its full image. -/
theorem extend_faces (h : LocalExtension C) :
    ∃ F : EnrichedFunctor SSet (SimplicialThickening J) C,
      ∀ a ha, (functor a).comp SSet F = B.face a ha := by
  obtain ⟨F, ho, hv⟩ := B.assemble h
  refine ⟨F, ?_⟩
  intro a ha
  apply enriched_ext
  · rintro ⟨i⟩
    exact (ho (a i)).trans (B.vertex a ha i).symm
  rintro ⟨i⟩ ⟨j⟩ m p
  obtain ⟨r, hr, hfix⟩ := retract_exists (Set.range a) (Set.range_nonempty a)
  have proper : ¬Function.Surjective r := by
    intro hs
    apply ha
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact hr y
  have e : r.comp a = a := OrderHom.ext _ _ <| funext fun x => hfix _ ⟨x, rfl⟩
  have hf : B.face a ha = (functor a).comp SSet (B.face r proper) := by
    have he : ∀ (b : J →o J) (hb : ¬Function.Surjective b), b = a → B.face a ha = B.face b hb := by
      rintro b hb rfl
      rfl
    exact (he _ _ e).trans (B.natural r proper a)
  change HEq (evaluate F (image a p)) (evaluate (B.face a ha) p)
  rw [hf]
  refine (hv _ (small_image ha p)).trans (B.value_heq _ _ r proper ?_)
  intro x hx
  rw [support_image] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact hfix _ ⟨t, rfl⟩

end Faces

/-- Dimension zero chooses an object. Positive dimensions use flag gluing. -/
theorem nerve_fill [Nonempty C] (h : LocalExtension C) (n : ℕ)
    (B : (∂Δ[n] : SSet) ⟶ SimplicialNerve C) :
    ∃ F : Δ[n] ⟶ SimplicialNerve C, ∂Δ[n].ι ≫ F = B := by
  cases n with
  | zero =>
    obtain ⟨A⟩ := ‹Nonempty C›
    let F : (SimplicialNerve C) _⦋0⦌ := constantFunctor _ A
    exact ⟨SSet.yonedaEquiv.symm F, SSet.boundary.hom_ext₀⟩
  | succ n =>
    let _ : Nontrivial (Vertices.{v} (n + 1)) :=
      ⟨⟨⟨0⟩, ⟨1⟩, fun h => Fin.zero_ne_one (congrArg ULift.down h)⟩⟩
    obtain ⟨F, hf⟩ := (facesOf B).extend_faces h
    exact ⟨_, glue_faces B F hf⟩

/-- The nerve is Kan and admits a simplicial contraction. -/
theorem nerve_contraction [Nonempty C] (h : LocalExtension C) :
    SSet.KanComplex (SimplicialNerve C) ∧
      ∃ y : (SimplicialNerve C) _⦋0⦌,
        Nonempty (SSet.Homotopy (𝟙 (SimplicialNerve C)) (SSet.const y)) :=
  Boundary.kan_and_contraction (nerve_fill h)

end GlobalResolutions.Coherent
