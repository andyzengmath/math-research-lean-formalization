module

public import GlobalResolutions.SmoothPoint
public import GlobalResolutions.CEFamily
public import GlobalResolutions.CEComponents

@[expose] public section

/-!
# Directional values of scalar components on parameter sets

The homogeneous component carries the action of smooth base functions
through the pullback along the given family.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ)

abbrev familyPart (k : ℕ) :=
  let _ := (functions h).algebra (RingGrade.base_zero _) (ScalarFamily.gradedComm P p)
  ↥(component (functions h) (ScalarFamily.gradedComm P p) (k : ℤ))

def familyRead (k : ℕ) (x : P) (t : ordered p) :
    familyPart h k →+ (Times p [⋀^Fin k]→L[ℝ] ℝ) :=
  let _ := (functions h).algebra (RingGrade.base_zero _) (ScalarFamily.gradedComm P p)
  (ScalarFamily.alternating x k t).toAddMonoidHom.comp
    (component (functions h) (ScalarFamily.gradedComm P p) (k : ℤ)).subtype.toAddMonoidHom

theorem familyRead_apply (k : ℕ) (x : P) (t : ordered p)
    (m : familyPart h k) (v : Fin k → Times p) :
    familyRead h k x t m v = ScalarFamily.value x k t v m.val := rfl

theorem familyRead_smul (k : ℕ) (x : P) (t : ordered p) (a : C^∞⟮I, N; ℝ⟯)
    (m : familyPart h k) (v : Fin k → Times p) :
    familyRead h k x t (a • m) v = fiberPoint I (σ x t) a * familyRead h k x t m v := by
  have ha : (functions h).hom a ∈ ScalarFamily.part P p 0 := pullFunction_mem h a
  change ScalarFamily.value x k t v ((functions h).hom a * m.val) =
    a (σ x t) * ScalarFamily.value x k t v m.val
  rw [ScalarFamily.value_mul ha, point_functions]

theorem familyRead_ext (k : ℕ) (m n : familyPart h k)
    (he : ∀ x t v, familyRead h k x t m v = familyRead h k x t n v) : m = n :=
  Subtype.ext (ScalarFamily.ext_value (k := k) m.property n.property he)

theorem familyRead_iff (k : ℕ) (b : P → ↥(ordered p) → (Fin k → Times p) → ℝ) :
    (∃ m, ∀ x t v, familyRead h k x t m v = b x t v) ↔
      ∃ F : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
        Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b x t v := by
  rw [← ScalarFamily.exists_value_iff b]
  constructor
  · rintro ⟨m, he⟩
    exact ⟨m.val, m.property, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨⟨a, ha⟩, he⟩

end GlobalResolutions.Kernel.CE
