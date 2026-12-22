module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import CohesiveK.RelationAlgebra

/-!
# Connections over a point and their associative algebra

In Proposition 5.2 only the spaces W = A¹ and Z = A² and the maps d and μ enter.
We use an arbitrary finite basis of W. The degree-two test uses all linear functionals
on Z and imposes no dimension assumption on Z.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Point

open Module LinearMap TensorProduct

universe u v

variable {k : Type u} [Field k] {V W Z : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

/-- Contract the form component against a functional. -/
def pair (V : Type*) [AddCommGroup V] [Module k V] (ℓ : Dual k W) :
    V ⊗[k] W →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp (ℓ.lTensor V)

@[simp] theorem pair_tmul (ℓ : Dual k W) (x : V) (w : W) :
    pair V ℓ (x ⊗ₜ[k] w) = ℓ w • x := by
  simp [pair]

/-- Every tensor is detected by its form coefficients, including in infinite dimension. -/
theorem pair_ext {x y : V ⊗[k] W} (h : ∀ ℓ : Dual k W, pair V ℓ x = pair V ℓ y) :
    x = y := by
  classical
  let b := Module.Free.chooseBasis k W
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  rw [equivFinsuppOfBasisRight_apply, equivFinsuppOfBasisRight_apply]
  exact h (b.coord i)

variable {ι : Type v} [Fintype ι] (b : Basis ι k W)

/-- Expand a connection in the basis of one-forms. -/
def form (X : ι → Module.End k V) : V →ₗ[k] V ⊗[k] W :=
  ∑ i, ((TensorProduct.mk k V W).flip (b i)).comp (X i)

theorem form_apply (X : ι → Module.End k V) (x : V) :
    form b X x = ∑ i, X i x ⊗ₜ[k] b i := by
  simp [form, LinearMap.sum_apply]

/-- The endomorphism at a specified one-form. -/
def coeff (D : V →ₗ[k] V ⊗[k] W) (i : ι) : Module.End k V :=
  (pair V (b.coord i)).comp D

@[simp] theorem coeff_form (X : ι → Module.End k V) : coeff b (form b X) = X := by
  classical
  funext i
  apply LinearMap.ext
  intro x
  simp [coeff, form_apply, map_sum, Basis.coord_apply, Finsupp.single_apply]

@[simp] theorem form_coeff (D : V →ₗ[k] V ⊗[k] W) : form b (coeff b D) = D := by
  classical
  apply LinearMap.ext
  intro x
  apply (equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  rw [equivFinsuppOfBasisRight_apply, equivFinsuppOfBasisRight_apply]
  change coeff b (form b (coeff b D)) i x = coeff b D i x
  rw [coeff_form]

variable (d : W →ₗ[k] Z) (μ : W →ₗ[k] W →ₗ[k] Z)

/-- Extension to one-forms by the right Leibniz rule, in coefficient degree zero. -/
def extend (D : V →ₗ[k] V ⊗[k] W) : V ⊗[k] W →ₗ[k] V ⊗[k] Z :=
  d.lTensor V + ((TensorProduct.lift μ).lTensor V).comp
    ((TensorProduct.assoc k V W W).toLinearMap.comp (D.rTensor W))

theorem extend_form (X : ι → Module.End k V) (x : V) (w : W) :
    extend d μ (form b X) (x ⊗ₜ[k] w) =
      x ⊗ₜ[k] d w + ∑ i, X i x ⊗ₜ[k] μ (b i) w := by
  simp [extend, form_apply, TensorProduct.sum_tmul]

/-- Flatness on coefficient vectors. -/
def Flat (D : V →ₗ[k] V ⊗[k] W) : Prop := (extend d μ D).comp D = 0

/-- The linear and ordered quadratic terms of the equation in §5. -/
def curvature {R : Type*} [Ring R] [Algebra k R] (X : ι → R) : R ⊗[k] Z :=
  (∑ i, X i ⊗ₜ[k] d (b i)) + ∑ i, ∑ j, (X i * X j) ⊗ₜ[k] μ (b i) (b j)

/-- Pair the universal curvature with ℓ in the free algebra on the dual basis. -/
def relation (ℓ : Dual k Z) : FreeAlgebra k ι :=
  pair _ ℓ (curvature b d μ (FreeAlgebra.ι k))

/-- All relations as the degree-two functional varies. -/
def equations : Set (FreeAlgebra k ι) := Set.range (relation b d μ)

/-- The algebra U_A of Proposition 5.2. -/
abbrev U := Rep.AlgebraOf (equations b d μ)

theorem pair_curvature {R : Type*} [Ring R] [Algebra k R]
    (X : ι → R) (ℓ : Dual k Z) :
    pair R ℓ (curvature b d μ X) =
      (∑ i, ℓ (d (b i)) • X i) +
        ∑ i, ∑ j, ℓ (μ (b i) (b j)) • (X i * X j) := by
  simp [curvature]

theorem eval_relation {R : Type*} [Ring R] [Algebra k R] (X : ι → R) (ℓ : Dual k Z) :
    FreeAlgebra.lift k X (relation b d μ ℓ) = pair R ℓ (curvature b d μ X) := by
  simp [relation, pair_curvature]

theorem curvature_eq_zero_iff {R : Type*} [Ring R] [Algebra k R] (X : ι → R) :
    curvature b d μ X = 0 ↔ ∀ r ∈ equations b d μ, FreeAlgebra.lift k X r = 0 := by
  constructor
  · rintro h _ ⟨ℓ, rfl⟩
    rw [eval_relation, h, map_zero]
  · intro h
    apply pair_ext
    intro ℓ
    rw [map_zero, ← eval_relation]
    exact h _ ⟨ℓ, rfl⟩

/-- Direct computation of the second application. The inner operator is X_j. -/
theorem square (X : ι → Module.End k V) (x : V) :
    extend d μ (form b X) (form b X x) =
      (∑ i, X i x ⊗ₜ[k] d (b i)) +
        ∑ i, ∑ j, X i (X j x) ⊗ₜ[k] μ (b i) (b j) := by
  rw [form_apply, map_sum]
  simp only [extend_form, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem pair_square (X : ι → Module.End k V) (x : V) (ℓ : Dual k Z) :
    pair V ℓ (extend d μ (form b X) (form b X x)) =
      pair (Module.End k V) ℓ (curvature b d μ X) x := by
  simp [square, pair_curvature, LinearMap.sum_apply, mul_apply_eq_comp]

/-- Flatness is exactly the tensor equation, with no commutativity hypothesis. -/
theorem flat_iff (X : ι → Module.End k V) :
    Flat d μ (form b X) ↔ curvature b d μ X = 0 := by
  constructor
  · intro h
    apply pair_ext
    intro ℓ
    apply LinearMap.ext
    intro x
    have hx : extend d μ (form b X) (form b X x) = 0 := DFunLike.congr_fun h x
    rw [← pair_square, hx, map_zero, map_zero, LinearMap.zero_apply]
  · intro h
    apply LinearMap.ext
    intro x
    apply pair_ext
    intro ℓ
    rw [comp_apply, pair_square, h, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Finite-dimensional left actions of U_A and flat connections on the same V.
The fixed-carrier correspondence in fact works for V of any dimension. -/
def connectionEquiv (V : Type*) [AddCommGroup V] [Module k V] :
    (U b d μ →ₐ[k] Module.End k V) ≃ {D : V →ₗ[k] V ⊗[k] W // Flat d μ D} :=
  (Rep.assignments (equations b d μ) _).trans
    { toFun := fun X ↦ ⟨form b X.val, (flat_iff b d μ _).mpr
        ((curvature_eq_zero_iff b d μ _).mpr X.property)⟩
      invFun := fun D ↦ ⟨coeff b D.val, (curvature_eq_zero_iff b d μ _).mp
        ((flat_iff b d μ _).mp (by rw [form_coeff]; exact D.property))⟩
      left_inv := fun X ↦ Subtype.ext (coeff_form b X.val)
      right_inv := fun D ↦ Subtype.ext (form_coeff b D.val) }

/-- The tensor horizontality condition of §4. -/
def Horizontal {V' : Type*} [AddCommGroup V'] [Module k V']
    (D : V →ₗ[k] V ⊗[k] W) (D' : V' →ₗ[k] V' ⊗[k] W) (f : V →ₗ[k] V') : Prop :=
  ∀ x, D' (f x) = f.rTensor W (D x)

theorem horizontal_iff {V' : Type*} [AddCommGroup V'] [Module k V']
    (X : ι → Module.End k V) (Y : ι → Module.End k V') (f : V →ₗ[k] V') :
    Horizontal (form b X) (form b Y) f ↔ ∀ i x, Y i (f x) = f (X i x) := by
  constructor
  · intro h i x
    have e := congrArg (pair V' (b.coord i)) (h x)
    classical
    simpa [form_apply, Basis.coord_apply, Finsupp.single_apply] using e
  · intro h x
    simp [form_apply, h]

theorem intertwining {V' : Type*} [AddCommGroup V'] [Module k V']
    (ρ : U b d μ →ₐ[k] Module.End k V) (σ : U b d μ →ₐ[k] Module.End k V')
    (f : V →ₗ[k] V') :
    Horizontal (connectionEquiv b d μ V ρ).val (connectionEquiv b d μ V' σ).val f ↔
      ∀ a x, σ a (f x) = f (ρ a x) := by
  let P := equations b d μ
  let X := fun i ↦ ρ (Rep.generator P i)
  let Y := fun i ↦ σ (Rep.generator P i)
  change Horizontal (form b X) (form b Y) f ↔ _
  rw [horizontal_iff]
  refine ⟨fun h a x ↦ ?_, fun h i x ↦ h (Rep.generator P i) x⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (TwoSidedIdeal.span P).asIdeal a
  have e := intertwine_eval (X := X) (Y := Y) h r x
  rw [show FreeAlgebra.lift k X r = ρ (Rep.project P r) from Rep.eval_project _ _,
    show FreeAlgebra.lift k Y r = σ (Rep.project P r) from Rep.eval_project _ _] at e
  exact e

end CohesiveK.Point
