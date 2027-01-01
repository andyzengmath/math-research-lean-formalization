module

public import GlobalResolutions.BalancedModule

@[expose] public section

/-!
# Scalars in degree zero

A graded map out of a degree-zero base has central image in a graded
commutative algebra. Restricting this scalar action to the reals recovers
the given real action.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

section

variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    {α : RingGrade A} {β : RingGrade B}

/-- All elements of the graded algebra have degree zero. -/
def RingGrade.DegreeZero (α : RingGrade A) : Prop := ∀ a, a ∈ α.grade.part 0

theorem ScalarMap.central (f : ScalarMap α β) (hα : α.DegreeZero) (hβ : β.GradedComm)
    (a : A) (b : B) : f.hom a * b = b * f.hom a := by
  induction b using β.grade.induction with
  | hom j b hb => rw [hβ (f.preserves (hα a)) hb, zero_mul, koszul_zero, one_smul]
  | add u v hu hv => rw [mul_add, add_mul, hu, hv]

end

variable {A B M : Type*} [CommRing A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    {α : RingGrade A} {β : RingGrade B}
    (f : ScalarMap α β) (hα : α.DegreeZero) (hβ : β.GradedComm)

/-- Centrality supplies the algebra structure over the coefficient ring. -/
@[instance_reducible]
def ScalarMap.algebra : Algebra A B :=
  f.hom.toRingHom.toAlgebra' (f.central hα hβ)

theorem ScalarMap.tower :
    let _ := f.algebra hα hβ
    IsScalarTower ℝ A B := by
  let _ := f.algebra hα hβ
  refine ⟨fun r a b => ?_⟩
  change f.hom (r • a) * b = r • (f.hom a * b)
  rw [map_smul, smul_mul_assoc]

theorem ScalarMap.mul_eq_smul (a : A) (b : B) :
    let _ := f.algebra hα hβ
    f.hom a * b = a • b := rfl

variable [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M]
    (G : Grading M) (stable : ∀ {i : ℤ} {x : M}, x ∈ G.part i → ∀ a : A, a • x ∈ G.part i)

/-- An A-module graded by A-stable real subspaces carries the corresponding right action. -/
def Right.ofModule : Right α M where
  grade := G
  act := ((LinearMap.lsmul A M).restrictScalars₁₂ ℝ ℝ).flip
  unit x := one_smul A x
  assoc x a b := by
    change b • a • x = (a * b) • x
    rw [smul_smul, mul_comm]
  act_mem := by
    intro i j x a hx ha
    change a • x ∈ G.part (i + j)
    by_cases h : a = 0
    · rw [h, zero_smul]
      exact zero_mem _
    let _ := α.grade.decomp
    rw [DirectSum.degree_eq_of_mem_mem α.grade.part ha (hα a) h, add_zero]
    exact stable hx a

theorem Right.ofModule_act (x : M) (a : A) :
    (Right.ofModule hα G stable).act x a = a • x := rfl

end GlobalResolutions.Kernel.Balanced
