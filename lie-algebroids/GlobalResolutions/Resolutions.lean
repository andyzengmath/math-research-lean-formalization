module

public import GlobalResolutions.CoherentNerve
public import GlobalResolutions.ResolvedMapping
public import GlobalResolutions.Matching

@[expose] public section

/-!
# Coherent comparison of resolutions

The strict input consists of a section functor, a common target, a
corepresenting object and a cotensor frame for each source. The mapping
objects are identified with the homs of a nonempty simplicial category.
Theorem 5.2 follows for these data from the lifting hypotheses on strict
arrows. The coherent nerve here is CategoryTheory.SimplicialNerve.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.Limits
open HomotopicalAlgebra
open scoped Simplicial

universe u v w t z

namespace GlobalResolutions

/-- Kan with a specified vertex and a homotopy from the identity to that vertex. -/
def ContractibleKan (X : SSet.{w}) : Prop :=
  SSet.KanComplex X ∧ ∃ x : X _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 X) (SSet.const x))

namespace Boundary

variable {X : SSet.{w}}

/-- The converse of extension is immediate for the boundary inclusions. -/
theorem of_extension
    (h : (MorphismProperty.monomorphisms SSet).rlp (terminal.from X)) (n : ℕ)
    (a : (∂Δ[n] : SSet) ⟶ X) : ∃ b : Δ[n] ⟶ X, ∂Δ[n].ι ≫ b = a := by
  have : HasLiftingProperty ∂Δ[n].ι (terminal.from X) :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq a ∂Δ[n].ι (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

theorem edge (h : (MorphismProperty.monomorphisms SSet).rlp (terminal.from X))
    (x y : X _⦋0⦌) : Nonempty (SSet.Edge x y) := by
  obtain ⟨H⟩ := homotopic h (SSet.const (X := X) x) (SSet.const y)
  let p := H.toSimplicialObjectHomotopy
  have at_zero (z : X _⦋0⦌) : (SSet.const (X := X) z).app _ x = z := by
    change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [SimplexCategory.const_eq_id]
    simp
  exact ⟨SSet.Edge.mk (p.h 0 x) (congr($(p.h_last_comp_δ_last 0) x).trans (at_zero x))
    (congr($(p.h_zero_comp_δ_zero 0) x).trans (at_zero y))⟩

end Boundary

variable {R : Type z} [Category.{w} R] [SimplicialCategory R]

/-- The two edges witnessing a homotopy inverse are chosen independently. -/
def HasInverseEdges {A B : R} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A,
    Nonempty (SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) ∧
    Nonempty (SSet.Edge (homEquiv' B B (g ≫ f)) (homEquiv' B B (𝟙 B)))

theorem inverse_edges (h : Coherent.LocalExtension R) {A B : R} (f : A ⟶ B) :
    HasInverseEdges f := by
  obtain ⟨x, _⟩ := (Boundary.kan_and_contraction (Boundary.of_extension (h B A))).2
  exact ⟨(homEquiv' B A).symm x, Boundary.edge (h A A) _ _, Boundary.edge (h B B) _ _⟩

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
    {V : Type*} [Category* V] [Abelian V]

/-- Coherent comparison, conditional on the strict presentation. One can use
Frame.ofDiagram to construct S from the simplicial cotensors and boundary
limits. The two lifting assumptions concern the strict category C alone. -/
theorem coherent_resolutions [Nonempty R]
    (sections : C ⥤ ChainComplex V ℤ) (Z : C)
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((sections.obj Z).X i))
    (Q Y : R → C) (S : ∀ A, Frame.{u,v,w} (Q A))
    (a : ∀ A, Q A ⟶ Z) (p : ∀ B, Y B ⟶ Z) (hp : ∀ B, QuasiIso (sections.map (p B)))
    (model : ∀ A B, sHom A B ≅ (S A).maps.obj (Y B))
    (cofibrant : ∀ A, LiftsAgainst (Q A) (trivialFibrations sections))
    (relative : ∀ A, (S A).RelativePreserves (trivialFibrations sections))
    (U : C ⥤ Type t) [U.Faithful] {k F T : Type t} [Field k]
    [AddCommGroup F] [Module k F] [AddCommGroup T] [Module k T]
    (anchor : U ⟶ (Functor.const C).obj T)
    (ρ : F →ₗ[k] T) (hρ : Function.Injective ρ)
    (Ω : ℕ → Type t) [∀ n, AddCommGroup (Ω n)] [∀ n, Module k (Ω n)]
    (e : ∀ n, Ω n)
    (ident : ∀ A n, U.obj (((S A).cell n).obj Z) ≃ Cotensor.pullback ρ (e n))
    (compatible : ∀ A n x,
      Cotensor.projection ρ (e n) (ident A n x) = anchor.app (((S A).cell n).obj Z) x) :
    (∀ A B (K : SSet.{w}) (f : K ⟶ sHom A B),
      f ≫ (model A B).hom ≫ (S A).maps.map (p B) = SSet.const ((S A).vertex (a A))) ∧
    Coherent.LocalExtension R ∧
    (∀ A B : R, ContractibleKan (sHom A B)) ∧
    (∀ {A B : R} (f : A ⟶ B), HasInverseEdges f) ∧
    ContractibleKan (SimplicialNerve R) := by
  have unique (A : R) := (S A).unique_over_anchor U anchor ρ hρ Ω e (ident A) (compatible A)
  have localExt : Coherent.LocalExtension R := by
    intro A B
    apply Boundary.extend
    intro n x
    obtain ⟨b, hb⟩ := (S A).fill (cofibrant A) (relative A) (p B)
      (augmentation_trivial sections _ (hp B) hZ) (a A) (unique A) n (x ≫ (model A B).hom)
    exact ⟨b ≫ (model A B).inv, by rw [← Category.assoc, hb]; simp⟩
  exact ⟨fun A _ _ _ => unique A _ _ _, localExt,
    fun A B => Boundary.kan_and_contraction (Boundary.of_extension (localExt A B)),
    fun f => inverse_edges localExt f, Coherent.nerve_contraction localExt⟩

end GlobalResolutions
