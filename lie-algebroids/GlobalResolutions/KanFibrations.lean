module

public import GlobalResolutions.FibrantSlices
public import GlobalResolutions.WeakHomotopyEquivalences

import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Trivial Kan fibrations and the relative cotensor rule

A map `p` of simplicial sets has the right lifting property for all monomorphisms if and only if it
has the right lifting property for the boundary inclusions `∂Δ[n] ⟶ Δ[n]`
(`rlp_monomorphisms_iff`). In this file the condition is written in Mathlib's form
`(MorphismProperty.monomorphisms SSet).rlp p`.

* `fibration_of_rlp`, `exists_section_of_rlp`, `isHomotopyEquivalence_of_rlp`: such a map is a Kan
  fibration. It has a section `s` with a fibrewise homotopy from `s ∘ p` to the identity, so it is
  a simplicial homotopy equivalence.
* `rlp_of_isWeakHomotopyEquivalence`, `rlp_monomorphisms_iff_of_kanComplex`: conversely, a Kan
  fibration between Kan complexes which is a weak homotopy equivalence has the right lifting
  property for all monomorphisms.
* `relative_cotensor_rule`: for a monomorphism `K ⟶ L` and a Kan fibration `X ⟶ Y` between Kan
  complexes the map `X^L ⟶ X^K ×_(Y^K) Y^L` is a Kan fibration, and it is a weak homotopy
  equivalence if `K ⟶ L` or `X ⟶ Y` is one. The theorems `rlp_pullbackObjObjπ_of_rlp`,
  `rlp_pullbackObjObjπ_of_anodyneExtensions` and
  `rlp_pullbackObjObjπ_of_isWeakHomotopyEquivalence` treat the individual cases. The first two
  do not need that `X` and `Y` are Kan complexes. The proofs of Theorem 4.2 and of Proposition 4.7
  of the paper apply this rule to the stalks of simplicial sheaves.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace GlobalResolutions.WeakHomotopy

open CylinderLifting

/-! ### Trivial fibrations -/

section TrivialFibrations

variable {E B : SSet.{u}} {p : E ⟶ B}

/-- A map of simplicial sets has the right lifting property for all monomorphisms if and only if it
has the right lifting property for the boundary inclusions `∂Δ[n] ⟶ Δ[n]`. -/
theorem rlp_monomorphisms_iff :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p ↔ ∀ n : ℕ, HasLiftingProperty ∂Δ[n].ι p := by
  rw [SSet.rlp_monomorphisms]
  refine ⟨fun h n => h _ (boundary_ι_mem_I n), fun h => ?_⟩
  rintro _ _ _ ⟨n⟩
  exact h n

/-- A map with the right lifting property for all monomorphisms is a Kan fibration. -/
theorem fibration_of_rlp (hp : (MorphismProperty.monomorphisms SSet).rlp p) : Fibration p := by
  rw [modelCategoryQuillen.fibration_iff]
  exact MorphismProperty.antitone_rlp J_le_monomorphisms p hp

/-- **A map with the right lifting property for the boundary inclusions is a fibrewise deformation
retraction.** Let `p : E ⟶ B` have the right lifting property for all monomorphisms. Then `p` has a
section `s`, and there is a homotopy `H : E × Δ[1] ⟶ E` from `s ∘ p` to the identity of `E` whose
image in `B` is constant. -/
theorem exists_section_of_rlp (hp : (MorphismProperty.monomorphisms SSet).rlp p) :
    ∃ s : B ⟶ E, s ≫ p = 𝟙 B ∧ ∃ H : E ⊗ Δ[1] ⟶ E,
      ι₀ ≫ H = p ≫ s ∧ ι₁ ≫ H = 𝟙 E ∧ H ≫ p = fst E Δ[1] ≫ p := by
  have := hp (initial.to B) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to E) (initial.to B) p (𝟙 B) := ⟨initial.hom_ext _ _⟩
  refine ⟨sq.lift, sq.fac_right, ?_⟩
  have := hp (Boundary.inclusion E) (MorphismProperty.monomorphisms.infer_property _)
  have sq' : CommSq (Boundary.pair (p ≫ sq.lift) (𝟙 E)) (Boundary.inclusion E) p
      (fst E Δ[1] ≫ p) := ⟨by
    ext n ⟨x, _ | _⟩
    · exact congr($(sq.fac_right).app n (p.app n x))
    · rfl⟩
  refine ⟨sq'.lift, ?_, ?_, sq'.fac_right⟩
  · ext n x
    exact congr($(sq'.fac_left).app n (x, false))
  · ext n x
    exact congr($(sq'.fac_left).app n (x, true))

/-- A map with the right lifting property for the boundary inclusions is a simplicial homotopy
equivalence. -/
theorem isHomotopyEquivalence_of_rlp (hp : (MorphismProperty.monomorphisms SSet).rlp p) :
    IsHomotopyEquivalence p := by
  obtain ⟨s, hs, H, h₀, h₁, _⟩ := exists_section_of_rlp hp
  refine ⟨s, .of_homotopy (nonempty_homotopy_iff.2 ⟨H, h₀, h₁⟩), ?_⟩
  rw [hs]

/-- **Lifting against trivial fibrations.** Let `B` be a Kan complex, and let `p : E ⟶ B` be a Kan
fibration which is a weak homotopy equivalence. Then `p` has the right lifting property for all
monomorphisms, in particular for the boundary inclusions `∂Δ[n] ⟶ Δ[n]`.

It is known that this holds for every simplicial set `B`. The proof here uses a homotopy inverse of
`p`, so it needs that `B`, and then also `E`, is a Kan complex. -/
theorem rlp_of_isWeakHomotopyEquivalence [KanComplex B] [Fibration p]
    (hp : IsWeakHomotopyEquivalence p) : (MorphismProperty.monomorphisms SSet).rlp p := by
  have : KanComplex E := isFibrant_of_fibration p
  -- a homotopy inverse `g` of `p` and the homotopy `G` from `p ∘ g` to the identity of `B`
  obtain ⟨g, hg₁, hg₂⟩ := isWeakHomotopyEquivalence_iff_isHomotopyEquivalence.1 hp
  obtain ⟨G, hG₀, hG₁⟩ := nonempty_homotopy_iff.1 (Homotopic.iff_nonempty_homotopy.1 hg₂)
  -- the end of a lift of `G` is a strict section `s`, and `s ∘ p` is homotopic to the identity
  obtain ⟨s, hs, hsp⟩ : ∃ s : B ⟶ E, s ≫ p = 𝟙 B ∧ Homotopic (p ≫ s) (𝟙 E) := by
    have := anodyneExtensions_ι₀ B p (mem_fibrations p)
    have sq : CommSq g ι₀ p G := ⟨hG₀.symm⟩
    refine ⟨ι₁ ≫ sq.lift, by rw [Category.assoc, sq.fac_right, hG₁], .trans ?_ hg₁⟩
    have h : Homotopic g (ι₁ ≫ sq.lift) :=
      .of_homotopy (nonempty_homotopy_iff.2 ⟨sq.lift, sq.fac_left, rfl⟩)
    exact h.symm.precomp p
  obtain ⟨H, hH₀, hH₁⟩ := nonempty_homotopy_iff.1 (Homotopic.iff_nonempty_homotopy.1 hsp)
  -- a homotopy from `s ∘ p` to the identity whose image in `B` is constant
  obtain ⟨H', hH'₀, hH'₁, hH'⟩ := exists_vertical_homotopy (p := p) (H₁ := H) (H₂ := H ≫ p ≫ s)
    (by rw [reassoc_of% hH₀, hH₀, reassoc_of% hs]) (by simp [hs])
  have hH'₀ : ι₀ ≫ H' = p ≫ s := by rw [hH'₀, reassoc_of% hH₁]
  have hH'₁ : ι₁ ≫ H' = 𝟙 E := hH'₁.trans hH₁
  have hH' : H' ≫ p = fst E Δ[1] ≫ p := by rw [hH', reassoc_of% hH₁]
  intro A X i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  -- the lift at the start is `s ∘ b`, and the homotopy over `A` leads to `a`
  obtain ⟨l, hl, hl₀, hl₁⟩ := exists_lift_zero (i := i) (p := p) (a ▷ Δ[1] ≫ H') (b ≫ s)
    (fst X Δ[1] ≫ b) (by rw [ι₀_comp_assoc, hH'₀, ← reassoc_of% sq.w]) (by
      rw [Category.assoc, hH', whiskerRight_fst_assoc, whiskerRight_fst_assoc, sq.w]) (by simp [hs])
  exact ⟨⟨⟨ι₁ ≫ l, by rw [← ι₁_comp_assoc, hl, ι₁_comp_assoc, hH'₁, Category.comp_id],
    by rw [Category.assoc, hl₁, ι₁_fst_assoc]⟩⟩⟩

/-- **Trivial fibrations over a Kan complex.** For a map `p : E ⟶ B` to a Kan complex the following
are equivalent: `p` is a Kan fibration and a weak homotopy equivalence; `p` has the right lifting
property for all monomorphisms. -/
theorem rlp_monomorphisms_iff_of_kanComplex [KanComplex B] :
    (MorphismProperty.monomorphisms SSet).rlp p ↔ Fibration p ∧ IsWeakHomotopyEquivalence p :=
  ⟨fun hp => ⟨fibration_of_rlp hp, (isHomotopyEquivalence_of_rlp hp).isWeakHomotopyEquivalence⟩,
    fun ⟨_, hp⟩ => rlp_of_isWeakHomotopyEquivalence hp⟩

end TrivialFibrations

/-! ### The relative cotensor rule -/

section Cotensor

variable {K L X Y : SSet.{u}} {i : K ⟶ L} {p : X ⟶ Y}

/-- **The relative cotensor rule for a trivial fibration.** If `i : K ⟶ L` is a monomorphism and if
`p : X ⟶ Y` has the right lifting property for all monomorphisms, then the map
`X^L ⟶ X^K ×_(Y^K) Y^L` has the right lifting property for all monomorphisms. -/
theorem rlp_pullbackObjObjπ_of_rlp [Mono i] (hp : (MorphismProperty.monomorphisms SSet).rlp p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (MorphismProperty.monomorphisms SSet).rlp sq.π := by
  intro A B j hj
  have : Mono j := hj
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j) sq]
  exact hp _ (mono_pushoutProduct i j)

/-- **The relative cotensor rule for an anodyne extension.** If `i : K ⟶ L` is an anodyne extension
and `p : X ⟶ Y` a Kan fibration, then the map `X^L ⟶ X^K ×_(Y^K) Y^L` has the right lifting property
for all monomorphisms. -/
theorem rlp_pullbackObjObjπ_of_anodyneExtensions (hi : anodyneExtensions i) [Fibration p]
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (MorphismProperty.monomorphisms SSet).rlp sq.π := by
  intro A B j hj
  have : Mono j := hj
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j) sq]
  exact anodyneExtensions_pushoutObjObjι' _ hi _ (mem_fibrations p)

/-- **The relative cotensor rule for a weak homotopy equivalence, absolute case.** If `i : K ⟶ L` is
a monomorphism and a weak homotopy equivalence and if `Y` is a Kan complex, then the restriction
`Y^L ⟶ Y^K` of the mapping spaces has the right lifting property for all monomorphisms. -/
theorem rlp_pre_of_isWeakHomotopyEquivalence [Mono i] (hi : IsWeakHomotopyEquivalence i)
    (Y : SSet.{u}) [KanComplex Y] :
    (MorphismProperty.monomorphisms SSet).rlp ((MonoidalClosed.pre i).app Y) :=
  rlp_of_isWeakHomotopyEquivalence (hi.isHomotopyEquivalence_pre Y).isWeakHomotopyEquivalence

/-- **The relative cotensor rule for a weak homotopy equivalence.** If `i : K ⟶ L` is a monomorphism
and a weak homotopy equivalence and if `p : X ⟶ Y` is a Kan fibration between Kan complexes, then
the map `X^L ⟶ X^K ×_(Y^K) Y^L` has the right lifting property for all monomorphisms. -/
theorem rlp_pullbackObjObjπ_of_isWeakHomotopyEquivalence [Mono i]
    (hi : IsWeakHomotopyEquivalence i) [KanComplex Y] [Fibration p]
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (MorphismProperty.monomorphisms SSet).rlp sq.π := by
  have : KanComplex X := isFibrant_of_fibration p
  -- the projection to `X^K` is a base change of `Y^L ⟶ Y^K`
  have h₁ : (MorphismProperty.monomorphisms SSet).rlp sq.fst :=
    MorphismProperty.of_isPullback sq.isPullback.flip (rlp_pre_of_isWeakHomotopyEquivalence hi Y)
  have := fibration_of_rlp h₁
  have h₂ : KanComplex ((MonoidalClosed.internalHom.obj (.op K)).obj X) :=
    inferInstanceAs (KanComplex ((ihom K).obj X))
  have : KanComplex sq.pt := isFibrant_of_fibration sq.fst
  have := fibration_pullbackObjObjπ sq
  refine rlp_of_isWeakHomotopyEquivalence
    ((isHomotopyEquivalence_of_rlp h₁).isWeakHomotopyEquivalence.of_postcomp ?_)
  rw [sq.π_fst]
  exact (hi.isHomotopyEquivalence_pre X).isWeakHomotopyEquivalence

/-- **The relative cotensor rule.** Let `i : K ⟶ L` be a monomorphism of simplicial sets and
`p : X ⟶ Y` a Kan fibration between Kan complexes. Then the map `X^L ⟶ X^K ×_(Y^K) Y^L` is a Kan
fibration. If `i` or `p` is a weak homotopy equivalence, then it is a trivial fibration.

The pull-back `X^K ×_(Y^K) Y^L` is given by an arbitrary pull-back square `sq`, and `sq.π` is the
map in question. Only `Y` is assumed to be a Kan complex, because then `X` is one. An anodyne
extension `i` is a monomorphism (`CylinderLifting.mono_of_anodyneExtensions`) and a weak homotopy
equivalence, so this case is included. -/
theorem relative_cotensor_rule [Mono i] [KanComplex Y] [Fibration p]
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    Fibration sq.π ∧ (IsWeakHomotopyEquivalence i ∨ IsWeakHomotopyEquivalence p →
      IsWeakHomotopyEquivalence sq.π) := by
  refine ⟨fibration_pullbackObjObjπ sq, fun h => ?_⟩
  have h' : (MorphismProperty.monomorphisms SSet).rlp sq.π := by
    rcases h with hi | hp
    · exact rlp_pullbackObjObjπ_of_isWeakHomotopyEquivalence hi sq
    · exact rlp_pullbackObjObjπ_of_rlp (rlp_of_isWeakHomotopyEquivalence hp) sq
  exact (isHomotopyEquivalence_of_rlp h').isWeakHomotopyEquivalence

end Cotensor

end GlobalResolutions.WeakHomotopy
