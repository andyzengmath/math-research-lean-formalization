module

public import CohesiveK.HeartInclusion
public import CohesiveK.SimpleGeneration

/-!
# Simple coordinates and the two ordinary comparison maps on H⁰

The heart is expressed both by tensor-valued connections and by horizontal
operators. The two presentations give the same stalk classes. Extension and
reduction are computed on all virtual classes in the same coordinates.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function
open Cubic.Twist (ComplexK₀ rankEquiv)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {J : Type w} (A : Positive k ι J)

/-- The comparison starting with original tensor-valued flat connections. -/
def flatToHo : Point.K₀ A.d₁ A.μ₁ ≃+ HoK₀ A :=
  (Point.repEquiv (Pi.basisFun k ι) A.d₁ A.μ₁).trans (heartToHo A)

theorem flatToHo_cls (M : Point.Connection A.d₁ A.μ₁) :
    flatToHo A (Point.cls M) =
      ((heartFunctor A).obj (Point.toRep (Pi.basisFun k ι) M)).hoClass := by
  change heartToHo A (Point.toRepMap _ _ _ (Point.cls M)) = _
  rw [Point.toRepMap_cls, heartToHo_cls]

/-- The direct sum of copies of ℤ over the simple isomorphism classes. -/
def hoCoords : HoK₀ A ≃+ (Rep.Irr A.equations →₀ ℤ) :=
  (hoEquiv A).symm.trans (triangleCoords A)

theorem hoCoords_cls (E : Bounded A) :
    hoCoords A E.hoClass = triangleCoords A E.triangleClass := by
  rw [hoCoords, AddEquiv.trans_apply, ← hoEquiv_cls, AddEquiv.symm_apply_apply]

theorem ho_generator (s : Rep.Irr A.equations) :
    hoCoords A (generator (A := A) s).hoClass = Finsupp.single s 1 := by
  rw [hoCoords_cls, generator_class]

theorem ho_simple (M : A.Heart) (h : CategoryTheory.Simple M) :
    hoCoords A ((heartFunctor A).obj M).hoClass =
      Finsupp.single (Rep.label (Rep.simple_iff_categorical.mpr h)) 1 := by
  rw [hoCoords_cls]
  exact triangle_simple A _

theorem ho_split : LeftInverse (hoAugmentation A) (hoUnit A) := by
  intro z
  change augmentation A ((hoEquiv A).symm (hoEquiv A (unit A z))) = z
  rw [AddEquiv.symm_apply_apply]
  exact split_triangle A z

variable [CharZero k]

theorem ho_unit_formula (z : ComplexK₀ k) :
    hoCoords A (hoUnit A z) =
      unitMap (Rep.label (trivial_simple A)) (rankEquiv k z) := by
  change triangleCoords A ((hoEquiv A).symm (hoEquiv A (unit A z))) = _
  rw [AddEquiv.symm_apply_apply, unit_formula]

theorem ho_augmentation_formula (z : HoK₀ A) :
    rankEquiv k (hoAugmentation A z) = dimensionMap Rep.weight (hoCoords A z) :=
  augmentation_formula A (fromHo A z)

theorem ho_criterion :
    (Bijective (hoUnit A) ↔ ∀ M, Point.Filtered A.d₁ A.μ₁ M) ∧
    (Bijective (hoAugmentation A) ↔ ∀ M, Point.Filtered A.d₁ A.μ₁ M) :=
  ⟨((hoEquiv A).bijective.of_comp_iff' (unit A)).trans (triangle_criterion A).1,
    (Bijective.of_comp_iff (augmentation A) (hoEquiv A).symm.bijective).trans
      (triangle_criterion A).2⟩

end CohesiveK.Bounded
