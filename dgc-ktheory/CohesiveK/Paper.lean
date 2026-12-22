module

public import CohesiveK
public import CohesiveK.ExactTriangle
public import CohesiveK.SimpleMorphisms
public import CohesiveK.TwistedModule
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Topological K-theory of cohesive modules — the algebra over a point

Use `import CohesiveK.Paper` for the following results. In the statements
below A⁰ = ℂ and A¹ has a finite basis ι. The set J indexes a homogeneous
basis of all higher forms and can be infinite. The coefficient spaces are
finite dimensional with a bounded ℤ-grading.

* §2. `Bounded.Differential.recover_total` and `Bounded.twisted_iff` relate
  the Leibniz, coefficient and twisted forms of the differential.
  `Bounded.commutator_sq` and `Bounded.commutator_comp` check the Hom differential.
* §4. `Bounded.Closed.homotopy_iff_bijective`, `Bounded.exact_triangle`,
  `Bounded.truncation_filtration` and `Bounded.triangle_euler` are the coefficient
  test, exact triangle, truncation and signed cohomology formula.
* Theorem II. `point_generators` checks the generation and morphism calculations.
  `point_k_zero` compares the ordinary Grothendieck groups with all exact
  sequences in the heart and all cone triangles up to homotopy equivalence.
* §5. `point_comparisons` gives the filtration criterion on those groups.
  `Point.connectionEquiv` and `Point.intertwining` describe the relation algebra.
  `cubic_example` and `cubic_triangulated` compute Example 5.3.

The spectral comparisons, general semisimple base and geometric applications
of the manuscript lie outside the scope of these statements.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Function Bounded
open Cubic.Twist (ComplexK₀ complexClass rankEquiv)

variable {ι : Type*} {J : Type*} [Fintype ι] (A : Positive ℂ ι J)

/-- The simple generators of the bounded homotopy category over a point.
Generation is expressed by closure under isomorphisms and triangles.
The H⁰ calculation uses the quotient by actual commutator boundaries. -/
theorem point_generators :
    (∀ P : Bounded A → Prop, TriangleClosed P →
      (∀ s, P (generator (A := A) s)) → ∀ E, P E) ∧
    (∀ s t j, j < 0 →
      homSpace (generator (A := A) s) (generator (A := A) t) j = ⊥) ∧
    (∀ s t, s ≠ t →
      Subsingleton (homCohomology (generator (A := A) s) (generator (A := A) t) 0)) ∧
    (∀ s, ∀ z : homCohomology (generator (A := A) s) (generator (A := A) s) 0,
      ∃! c : ℂ, z = c • (Closed.id (generator (A := A) s)).classOf) :=
  ⟨fun _ h ↦ h.all,
    fun s t _ hj ↦ stalk_negative (representative (A := A) s) (representative (A := A) t) hj,
    fun _ _ h ↦ generator_orthogonal h, generator_scalar⟩

/-- The ordinary K₀ isomorphism in Theorem II, with its action on every
object of the heart, the integral basis, and both comparison maps. -/
theorem point_k_zero :
    (∃ e : Point.K₀ A.d₁ A.μ₁ ≃+ TriangleK₀ A, ∀ M, e (Point.cls M) =
      (stalk 0 (Point.toRep (Pi.basisFun ℂ ι) M)).triangleClass) ∧
    (∃ (r : ComplexK₀ ℂ ≃+ ℤ) (c : TriangleK₀ A ≃+ (Rep.Irr A.equations →₀ ℤ)),
      (∀ Z, r (complexClass Z) = Z.val.euler) ∧
      (∀ M : A.Heart, ∀ h : M.Simple,
        c (stalk 0 M).triangleClass = Finsupp.single (Rep.label h) 1) ∧
      (∀ z, c (unit A z) = unitMap (Rep.label (trivial_simple A)) (r z)) ∧
      ∀ w, r (augmentation A w) = dimensionMap Rep.weight (c w)) :=
  ⟨⟨heartEquiv A, heartEquiv_cls A⟩,
    ⟨rankEquiv ℂ, triangleCoords A, Cubic.Twist.rank_class ℂ, fun _ ↦ triangle_simple A,
      unit_formula A, augmentation_formula A⟩⟩

/-- The ordinary group criterion of §5 for extension and reduction of complexes. -/
theorem point_comparisons :
    LeftInverse (augmentation A) (unit A) ∧
    (Bijective (unit A) ↔ ∀ M, Point.Filtered A.d₁ A.μ₁ M) ∧
    (Bijective (augmentation A) ↔ ∀ M, Point.Filtered A.d₁ A.μ₁ M) :=
  ⟨split_triangle A, triangle_criterion A⟩

end CohesiveK
