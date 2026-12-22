module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import CohesiveK.Operators
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# An associative algebra presented by generators and relations

The action of the quotient is uniquely determined by the operators and conversely.
The equivalence is over the underlying vector spaces and identifies the actual linear
maps on both sides.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open Function Module

universe u v

variable {k : Type u} [Field k] {ι : Type v}

/-- Quotient of the free associative algebra by the two-sided ideal of relations. -/
abbrev AlgebraOf (P : Set (FreeAlgebra k ι)) :=
  FreeAlgebra k ι ⧸ (TwoSidedIdeal.span P).asIdeal

/-- The quotient map. -/
def project (P : Set (FreeAlgebra k ι)) : FreeAlgebra k ι →ₐ[k] AlgebraOf P :=
  Ideal.Quotient.mkₐ k _

/-- Image of one of the free generators. -/
def generator (P : Set (FreeAlgebra k ι)) (i : ι) : AlgebraOf P :=
  project P (FreeAlgebra.ι k i)

variable {P : Set (FreeAlgebra k ι)} {R : Type*} [Ring R] [Algebra k R]

theorem project_rel {r : FreeAlgebra k ι} (hr : r ∈ P) : project P r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
    (TwoSidedIdeal.subset_span hr))

/-- Evaluate a word in the images of the generators. -/
theorem eval_project (ρ : AlgebraOf P →ₐ[k] R) (r : FreeAlgebra k ι) :
    FreeAlgebra.lift k (fun i ↦ ρ (generator P i)) r = ρ (project P r) := by
  have eq : FreeAlgebra.lift k (fun i ↦ ρ (generator P i)) = ρ.comp (project P) :=
    FreeAlgebra.hom_ext (funext fun i ↦ FreeAlgebra.lift_ι_apply _ _)
  exact DFunLike.congr_fun eq r

theorem generator_ext {ρ σ : AlgebraOf P →ₐ[k] R}
    (h : ∀ i, ρ (generator P i) = σ (generator P i)) : ρ = σ :=
  Ideal.Quotient.algHom_ext k (FreeAlgebra.hom_ext (funext h))

/-- An assignment annihilating the generating relations kills their two-sided ideal. -/
def realize (X : ι → R) (h : ∀ r ∈ P, FreeAlgebra.lift k X r = 0) :
    AlgebraOf P →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (FreeAlgebra.lift k X) fun r hr ↦ by
    have inc : TwoSidedIdeal.span P ≤ TwoSidedIdeal.ker (FreeAlgebra.lift k X) :=
      TwoSidedIdeal.span_le.mpr fun a ha ↦ (TwoSidedIdeal.mem_ker _).mpr (h a ha)
    exact (TwoSidedIdeal.mem_ker _).mp (inc (TwoSidedIdeal.mem_asIdeal.mp hr))

theorem realize_project (X : ι → R) (h : ∀ r ∈ P, FreeAlgebra.lift k X r = 0)
    (r : FreeAlgebra k ι) :
    realize X h (project P r) = FreeAlgebra.lift k X r := by
  unfold realize project
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

@[simp] theorem realize_generator (X : ι → R)
    (h : ∀ r ∈ P, FreeAlgebra.lift k X r = 0) (i : ι) :
    realize X h (generator P i) = X i :=
  (realize_project X h _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The universal property, with arbitrary noncommutative target. -/
def assignments (P : Set (FreeAlgebra k ι)) (R : Type*) [Ring R] [Algebra k R] :
    (AlgebraOf P →ₐ[k] R) ≃ {X : ι → R // ∀ r ∈ P, FreeAlgebra.lift k X r = 0} where
  toFun ρ := ⟨fun i ↦ ρ (generator P i), fun r hr ↦ by
    rw [eval_project, project_rel hr, map_zero]⟩
  invFun X := realize X.val X.property
  left_inv _ := generator_ext (realize_generator _ _)
  right_inv _ := Subtype.ext (funext (realize_generator _ _))

/-- The action associated to a system of operators. -/
def action (A : Rep P) : AlgebraOf P →ₐ[k] Module.End k A.V := realize A.X A.rel

@[simp] theorem action_generator (A : Rep P) (i : ι) :
    A.action (generator P i) = A.X i := realize_generator _ _ _

/-- Conversely, take the operators of a left representation. -/
abbrev ofAction {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : AlgebraOf P →ₐ[k] Module.End k V) : Rep P where
  V := V
  X := (assignments P _ ρ).val
  rel := (assignments P _ ρ).property

@[simp] theorem action_ofAction {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : AlgebraOf P →ₐ[k] Module.End k V) :
    (ofAction ρ).action = ρ :=
  (assignments P _).symm_apply_apply ρ

theorem ofAction_action (A : Rep P) : ofAction A.action = A := by
  have h : (assignments P _ A.action).val = A.X := funext A.action_generator
  unfold ofAction
  simp only [h]

/-- Checking horizontality on the generators suffices to intertwine the left actions. -/
theorem hom_iff_action {A B : Rep P} (f : A.V →ₗ[k] B.V) :
    Hom A B f ↔ ∀ a, ∀ x, B.action a (f x) = f (A.action a x) := by
  constructor
  · intro hf a x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (TwoSidedIdeal.span P).asIdeal a
    change realize B.X B.rel (project P r) (f x) = f (realize A.X A.rel (project P r) x)
    rw [realize_project, realize_project]
    exact intertwine_eval hf r x
  · intro hf i x
    rw [← A.action_generator i, ← B.action_generator i]
    exact hf _ _

end CohesiveK.Rep
