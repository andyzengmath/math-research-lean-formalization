module

public import CohesiveK.Coefficients
public import CohesiveK.Comparison
public import CohesiveK.Lines
public import CohesiveK.Maps
public import CohesiveK.Representations
public import Mathlib.Basic.Complex.Basic

/-!
# Topological K-theory of cohesive modules — algebraic calculations

The example is over ℂ. The first theorem computes the exact Grothendieck group of flat
connections. The second computes the triangle presentation for all bounded twists,
using the same two lines. The application to Blanc's theory uses Theorem II of the
manuscript. See `CohesiveK.Cubic.Flat.transport` for the comparison hypotheses.
-/

public section

namespace CohesiveK

open Cubic Cubic.Flat Function

/-- Example 5.3 over ℂ. The augmentation induces the indicated cohomology isomorphism.
The unit and dimension maps for the same algebra are split but each fails to be bijective. -/
theorem cubic_example :
    (∃ e : Cohomology (d (k := ℂ)) square_zero ≃ₗ[ℂ] ℂ,
      ∀ v : (d (k := ℂ)).ker, e (Submodule.Quotient.mk v) = v.val.1) ∧
    (∃ c : K₀ ℂ ≃+ ℤ × ℤ, (∀ n, c (fromUnit ℂ n) = (n, 0)) ∧
      ∀ z, forget ℂ z = (c z).1 + (c z).2) ∧
    LeftInverse (forget ℂ) (fromUnit ℂ) ∧ ¬ Surjective (fromUnit ℂ) ∧
    ¬ Injective (forget ℂ) ∧ ¬ Nonempty (ℤ ≃+ K₀ ℂ) :=
  ⟨⟨augmentationEquiv ℂ, augmentationEquiv_mk⟩,
    ⟨kZeroEquiv ℂ, unit_coords ℂ, forget_coords ℂ⟩,
    split ℂ, (failures ℂ).1, (failures ℂ).2, not_integer ℂ⟩

/-- The algebraic comparison for all bounded cohesive modules of Example 5.3.
The source and target are presented using bounded complexes of coefficient spaces.
The middle group uses all distinguished triangles of the cubic model. -/
theorem cubic_triangulated :
    (∃ e : K₀ ℂ ≃+ Twist.TriangleK₀ ℂ, ∀ M, e (cls M) = (Twist.stalk 0 M).triangleClass) ∧
    (∃ (r : Twist.ComplexK₀ ℂ ≃+ ℤ) (c : Twist.TriangleK₀ ℂ ≃+ ℤ × ℤ),
      (∀ Z, r (Twist.complexClass Z) = Z.val.euler) ∧
      (∀ z, c (Twist.unit ℂ z) = (r z, 0)) ∧
      (∀ w, r (Twist.augmentation ℂ w) = (c w).1 + (c w).2)) ∧
    LeftInverse (Twist.augmentation ℂ) (Twist.unit ℂ) ∧
    ¬ Surjective (Twist.unit ℂ) ∧ ¬ Injective (Twist.augmentation ℂ) ∧
    ¬ Nonempty (Twist.ComplexK₀ ℂ ≃+ Twist.TriangleK₀ ℂ) :=
  ⟨⟨Twist.stalkEquiv ℂ, Twist.stalkEquiv_cls ℂ⟩,
    ⟨Twist.rankEquiv ℂ, Twist.triangleCoords ℂ, Twist.rank_class ℂ, Twist.unit_formula ℂ,
      Twist.augmentation_formula ℂ⟩,
    Twist.split_comparison ℂ, (Twist.comparison_fails ℂ).1, (Twist.comparison_fails ℂ).2,
    Twist.no_abstract_iso ℂ⟩

end CohesiveK
