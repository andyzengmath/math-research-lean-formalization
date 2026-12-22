module

public import CohesiveK.Point

/-!
# The positive part of a based algebra over a point

Write A = k ⊕ P with P in positive degrees. Use a homogeneous basis of P indexed
by ι ⊕ J. The first summand consists of the one-forms. The second may be infinite
in any degree and can contain forms of arbitrarily high degree.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}

/-- A component of a connection lowers coefficient degree by form degree minus one. -/
def dropBy (height : J → ℕ) : ι ⊕ J → ℕ
  | .inl _ => 0
  | .inr j => height j + 1

/-- Positive part of a nonnegatively graded uncurved dga with degree zero k.
The product is ordered. Scalars act by scalar multiplication and have zero differential. -/
structure Positive (k : Type u) [Field k] (ι : Type v) (J : Type w) where
  P : Type u
  [group : AddCommGroup P]
  [space : Module k P]
  b : Basis (ι ⊕ J) k P
  height : J → ℕ
  d : Module.End k P
  mul : P →ₗ[k] P →ₗ[k] P
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  d_sq : ∀ x, d (d x) = 0
  d_grade : ∀ a c, b.coord c (d (b a)) ≠ 0 →
    dropBy height c = dropBy height a + 1
  mul_grade : ∀ a b' c, b.coord c (mul (b a) (b b')) ≠ 0 →
    dropBy height c = dropBy height a + dropBy height b' + 1
  leibniz : ∀ a y, d (mul (b a) y) =
    mul (d (b a)) y + (-1 : k) ^ (dropBy height a + 1) • mul (b a) (d y)

attribute [instance] Positive.group Positive.space

namespace Positive

variable (A : Positive k ι J)

/-- Coefficient-degree drop at a form coordinate. -/
abbrev drop := dropBy (ι := ι) A.height

/-- The basis one-forms. -/
abbrev oneForm (i : ι) := A.b (.inl i)

/-- Coefficient of a form in a tensor. -/
abbrev component {V : Type*} [AddCommGroup V] [Module k V] (a : ι ⊕ J) :
    V ⊗[k] A.P →ₗ[k] V := Point.pair V (A.b.coord a)

@[simp] theorem component_tmul {V : Type*} [AddCommGroup V] [Module k V]
    (a : ι ⊕ J) (x : V) (p : A.P) :
    A.component a (x ⊗ₜ[k] p) = A.b.coord a p • x := Point.pair_tmul _ _ _

theorem ext {V : Type*} [AddCommGroup V] [Module k V] {z z' : V ⊗[k] A.P}
    (h : ∀ a, A.component a z = A.component a z') : z = z' := by
  classical
  apply (equivFinsuppOfBasisRight A.b).injective
  apply Finsupp.ext
  intro a
  rw [equivFinsuppOfBasisRight_apply, equivFinsuppOfBasisRight_apply]
  exact h a

theorem component_map {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : ι ⊕ J) (f : V →ₗ[k] W) (z : V ⊗[k] A.P) :
    A.component a (f.rTensor A.P z) = f (A.component a z) := by
  induction z with
  | tmul => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem map_injective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} (hf : Function.Injective f) :
    Function.Injective (f.rTensor A.P) := by
  intro x y h
  apply A.ext
  intro a
  apply hf
  rw [← A.component_map, ← A.component_map, h]

theorem d_no_one (i : ι) (x : A.P) : A.b.coord (.inl i) (A.d x) = 0 := by
  have h : (A.b.coord (.inl i)).comp A.d = 0 := by
    apply A.b.ext
    intro a
    by_contra hn
    have bad : 0 = A.drop a + 1 := A.d_grade _ _ hn
    omega
  exact DFunLike.congr_fun h x

theorem mul_no_one (i : ι) (x y : A.P) : A.b.coord (.inl i) (A.mul x y) = 0 := by
  have h : A.mul.compr₂ (A.b.coord (.inl i)) = 0 := by
    apply A.b.ext
    intro a
    apply A.b.ext
    intro c
    by_contra hn
    have bad : 0 = A.drop a + A.drop c + 1 := A.mul_grade _ _ _ hn
    omega
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- Right multiplication by a positive form. -/
def right {V : Type*} [AddCommGroup V] [Module k V] (a : A.P) :
    Module.End k (V ⊗[k] A.P) := (A.mul.flip a).lTensor V

@[simp] theorem right_tmul {V : Type*} [AddCommGroup V] [Module k V]
    (a : A.P) (x : V) (p : A.P) :
    A.right a (x ⊗ₜ[k] p) = x ⊗ₜ[k] A.mul p a := rfl

theorem right_assoc {V : Type*} [AddCommGroup V] [Module k V]
    (a b : A.P) (z : V ⊗[k] A.P) :
    A.right b (A.right a z) = A.right (A.mul a b) z := by
  induction z with
  | tmul => simp [A.assoc]
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem right_map {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : A.P) (f : V →ₗ[k] W) (z : V ⊗[k] A.P) :
    A.right a (f.rTensor A.P z) = f.rTensor A.P (A.right a z) := by
  induction z with
  | tmul => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem right_no_one {V : Type*} [AddCommGroup V] [Module k V] (i : ι) (a : A.P)
    (z : V ⊗[k] A.P) : A.component (.inl i) (A.right a z) = 0 := by
  induction z with
  | tmul => simp [A.mul_no_one]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, zero_add]

variable [Fintype ι]

/-- Differential of one-forms, with values in all positive forms. -/
def d₁ : (ι → k) →ₗ[k] A.P := (Pi.basisFun k ι).constr k (fun i ↦ A.d (A.oneForm i))

/-- Multiplication of two one-forms, in their given order. -/
def μ₁ : (ι → k) →ₗ[k] (ι → k) →ₗ[k] A.P :=
  (Pi.basisFun k ι).constr k fun i ↦
    (Pi.basisFun k ι).constr k fun j ↦ A.mul (A.oneForm i) (A.oneForm j)

@[simp] theorem d₁_basis (i : ι) :
    A.d₁ (Pi.basisFun k ι i) = A.d (A.oneForm i) := by
  simp only [d₁, Basis.constr_basis]

@[simp] theorem μ₁_basis (i j : ι) :
    A.μ₁ (Pi.basisFun k ι i) (Pi.basisFun k ι j) = A.mul (A.oneForm i) (A.oneForm j) := by
  simp only [μ₁, Basis.constr_basis]

/-- Exactly the relations of Proposition 5.2. Testing in the ambient space of positive
forms allows an arbitrary degree-two space. -/
abbrev equations := Point.equations (Pi.basisFun k ι) A.d₁ A.μ₁

abbrev Heart := Rep A.equations

end Positive

end CohesiveK
