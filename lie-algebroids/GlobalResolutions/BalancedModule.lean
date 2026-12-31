module

public import GlobalResolutions.BalancedGrading
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

/-!
# Graded real algebras and right modules

Scalar maps here preserve multiplication and degree. Commutation with a
differential enters only when a connection is extended.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B C M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [Ring C] [Algebra ℝ C]
  [AddCommGroup M] [Module ℝ M]

structure RingGrade (A : Type*) [Ring A] [Algebra ℝ A] where
  grade : Grading A
  one_mem : (1 : A) ∈ grade.part 0
  mul_mem : ∀ {i j : ℤ} {a b : A}, a ∈ grade.part i → b ∈ grade.part j →
    a * b ∈ grade.part (i + j)

/-- Graded commutativity, used when forms move past the coefficient factor. -/
def RingGrade.GradedComm (α : RingGrade A) : Prop :=
  ∀ {i j : ℤ} {a b : A}, a ∈ α.grade.part i → b ∈ α.grade.part j →
    a * b = koszul (i * j) • (b * a)

structure ScalarMap (α : RingGrade A) (β : RingGrade B) where
  hom : A →ₐ[ℝ] B
  preserves : ∀ {i : ℤ} {a : A}, a ∈ α.grade.part i → hom a ∈ β.grade.part i

variable {α : RingGrade A} {β : RingGrade B} {γ : RingGrade C}

def ScalarMap.comp (g : ScalarMap β γ) (f : ScalarMap α β) : ScalarMap α γ where
  hom := g.hom.comp f.hom
  preserves h := g.preserves (f.preserves h)

structure Right (α : RingGrade A) (M : Type*) [AddCommGroup M] [Module ℝ M] where
  grade : Grading M
  act : M →ₗ[ℝ] A →ₗ[ℝ] M
  unit : ∀ x, act x 1 = x
  assoc : ∀ x a b, act (act x a) b = act x (a * b)
  act_mem : ∀ {i j : ℤ} {x : M} {a : A}, x ∈ grade.part i → a ∈ α.grade.part j →
    act x a ∈ grade.part (i + j)

end GlobalResolutions.Kernel.Balanced
