module

public import CohesiveK.Paper
public import CohesiveK.ConeGeneration
public import CohesiveK.HoComparison

/-!
# The ordinary comparison for cohesive modules over a point

Import `CohesiveK.Ordinary` for the categorical form of the algebraic results
in Sections 2, 4 and 5 of *Topological K-theory of cohesive modules*.

The degree-zero algebra is ℂ. Choose a basis ι of the finite-dimensional
one-forms and a homogeneous basis J of the higher forms. There is no bound
on their degrees or dimensions.

* `point_heart` gives the abelian finite-length category, its fully faithful
  inclusion and the cone calculation for every short exact sequence.
* `point_cone_generators` gives generation by simple stalks under shifts and
  ordinary cones, with the morphism conditions of the generator argument.
* `point_ordinary` gives the K₀ isomorphisms, basis and comparison maps.
  `Bounded.HoK₀` uses categorical isomorphism classes and the relation
  [F] = [E] + [Cone(u)] for each arrow u : E ⟶ F of H⁰.
  `Bounded.ho_euler` computes the class of an arbitrary bounded object.

The manuscript's spectral realization, general semisimple base and geometry
are beyond the scope of this ordinary calculation.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open CategoryTheory Function Bounded
open Cubic.Twist (ComplexK₀ complexClass rankEquiv)

variable {ι : Type*} {J : Type*} [Fintype ι] (A : Positive ℂ ι J)

/-- The heart in one-form coordinates, with the categorical and operator
descriptions of simplicity and exactness identified. -/
theorem point_heart :
    Nonempty (Abelian A.Heart) ∧
    (∀ M : A.Heart, IsArtinianObject M ∧ IsNoetherianObject M ∧ (M.Simple ↔ Simple M)) ∧
    (∀ M N T : A.Heart, Rep.ShortExact M N T ↔
      ∃ (i : M ⟶ N) (p : N ⟶ T) (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact) ∧
    Nonempty (heartFunctor A).FullyFaithful ∧
    ∀ {M N T : A.Heart} (i : M ⟶ N) (p : N ⟶ T) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact →
        coneClass ((heartFunctor A).map i) = ((heartFunctor A).obj T).objClass :=
  ⟨⟨inferInstance⟩, fun M ↦ ⟨Rep.artinian M, Rep.noetherian M, Rep.simple_iff_categorical⟩,
    fun _ _ _ ↦ Rep.shortExact_iff_categorical, ⟨heartFullyFaithful A⟩, heartFunctor_cone⟩

/-- The generator calculation in the actual linear category with Hom = H⁰. -/
theorem point_cone_generators :
    (∀ P : Bounded A → Prop, ConeClosed P →
      (∀ s, P (generator (A := A) s)) → ∀ E, P E) ∧
    (∀ s t j, j < 0 →
      homSpace (generator (A := A) s) (generator (A := A) t) j = ⊥) ∧
    (∀ s t, s ≠ t → Subsingleton (generator (A := A) s ⟶ generator (A := A) t)) ∧
    ∀ s, ∀ f : generator (A := A) s ⟶ generator (A := A) s,
      ∃! c : ℂ, f = c • 𝟙 (generator (A := A) s) :=
  ⟨fun _ h ↦ h.all, (point_generators A).2⟩

/-- Ordinary part of Theorem II and the point criterion of §5.
The unit and augmentation have the same source and target coordinates. -/
theorem point_ordinary :
    (∃ e : Point.K₀ A.d₁ A.μ₁ ≃+ HoK₀ A, ∀ M, e (Point.cls M) =
      ((heartFunctor A).obj (Point.toRep (Pi.basisFun ℂ ι) M)).hoClass) ∧
    (∃ (r : ComplexK₀ ℂ ≃+ ℤ) (c : HoK₀ A ≃+ (Rep.Irr A.equations →₀ ℤ)),
      (∀ Z, r (complexClass Z) = Z.val.euler) ∧
      (∀ s, c (generator (A := A) s).hoClass = Finsupp.single s 1) ∧
      (∀ z, c (hoUnit A z) = unitMap (Rep.label (trivial_simple A)) (r z)) ∧
      ∀ w, r (hoAugmentation A w) = dimensionMap Rep.weight (c w)) ∧
    LeftInverse (hoAugmentation A) (hoUnit A) ∧
    (Bijective (hoUnit A) ↔ ∀ M, Point.Filtered A.d₁ A.μ₁ M) ∧
    (Bijective (hoAugmentation A) ↔ ∀ M, Point.Filtered A.d₁ A.μ₁ M) :=
  ⟨⟨flatToHo A, flatToHo_cls A⟩,
    ⟨rankEquiv ℂ, hoCoords A, Cubic.Twist.rank_class ℂ, ho_generator A,
      ho_unit_formula A, ho_augmentation_formula A⟩,
    ho_split A, ho_criterion A⟩

end CohesiveK
