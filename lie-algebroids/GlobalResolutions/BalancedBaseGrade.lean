module

public import GlobalResolutions.BalancedBase

@[expose] public section

/-!
# The canonical grading of a degree-zero base algebra
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable (A : Type*) [Ring A] [Algebra ℝ A]

/-- The part of degree `i` of an algebra which is concentrated in degree zero. -/
def basePart (i : ℤ) : Submodule ℝ A :=
  if i = 0 then ⊤ else ⊥

theorem baseInternal : DirectSum.IsInternal (basePart A) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    by_cases hi : i = 0
    · subst i
      have h : (⨆ j, ⨆ (_ : j ≠ (0 : ℤ)), basePart A j) ≤ ⊥ :=
        iSup₂_le fun j hj => by simp [basePart, hj]
      rw [le_bot_iff.mp h]
      exact disjoint_bot_right
    · simp [basePart, hi]
  · exact Submodule.eq_top_iff'.mpr fun x =>
      Submodule.mem_iSup_of_mem 0 (by simp [basePart])

/-- The real algebra `A` as a graded algebra which is concentrated in degree zero. -/
def RingGrade.base : RingGrade A where
  grade := ⟨basePart A, (baseInternal A).chooseDecomposition⟩
  one_mem := by simp [basePart]
  mul_mem := by
    intro i j x y hx hy
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [basePart]
      · simp [basePart, hj] at hy
        rw [hy, mul_zero]
        exact zero_mem _
    · simp [basePart, hi] at hx
      rw [hx, zero_mul]
      exact zero_mem _

theorem RingGrade.base_zero : (RingGrade.base A).DegreeZero := by
  intro a
  change a ∈ basePart A 0
  simp [basePart]

variable {A} {B : Type*} [Ring B] [Algebra ℝ B] {β : RingGrade B}

/-- A homomorphism from `A` to the part of degree zero of a graded algebra, as a homomorphism of
graded algebras. -/
def ScalarMap.fromBase (f : A →ₐ[ℝ] B) (hf : ∀ a, f a ∈ β.grade.part 0) :
    ScalarMap (RingGrade.base A) β where
  hom := f
  preserves := by
    intro i a ha
    by_cases hi : i = 0
    · rw [hi]
      exact hf a
    · change a ∈ basePart A i at ha
      simp [basePart, hi] at ha
      rw [ha, map_zero]
      exact zero_mem _

end GlobalResolutions.Kernel.Balanced
