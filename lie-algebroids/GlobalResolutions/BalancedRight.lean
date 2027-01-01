module

public import GlobalResolutions.BalancedTensorGrade
public import GlobalResolutions.BalancedAction

@[expose] public section

/-!
# The graded right module obtained by extension of scalars
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [AddCommGroup M] [Module ℝ M]
  {α : RingGrade A} {β : RingGrade B}
  (V : Right α M) (f : ScalarMap α β)

/-- The graded right `B`-module `V ⊗_A B`. The degree of `x ⊗ b` is the sum of the degrees of `x`
and `b`. -/
def extend : Right β (Extension V f) where
  grade := totalGrade V f
  act := rightAction V f
  unit := rightAction_unit V f
  assoc := rightAction_assoc V f
  act_mem := by
    intro i j z b hz hb
    refine grade_induction V f hz ?_ ?_
    · intro k l x a hx ha hkl
      rw [rightAction_gen, ← hkl, add_assoc]
      exact gen_mem V f hx (β.mul_mem ha hb)
    · intro u v hu hv
      rw [map_add, LinearMap.add_apply]
      exact add_mem hu hv

theorem extend_act_gen (x : M) (b c : B) :
    (extend V f).act (gen V f x b) c = gen V f x (b * c) :=
  rightAction_gen V f x b c

end GlobalResolutions.Kernel.Balanced
