module

public import GlobalResolutions.BalancedTensor

@[expose] public section

/-!
# The right action on the balanced tensor product
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [AddCommGroup M] [Module ℝ M]
  {α : RingGrade A} {β : RingGrade B}
  (V : Right α M) (f : ScalarMap α β)

/-- The trilinear map `(x, b, c) ↦ x ⊗ b * c`, which defines the right action of `B`. -/
def rightOnGenerators : M →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] Extension V f :=
  LinearMap.mk₂ ℝ (fun x b => (gen V f x).comp (LinearMap.mul ℝ B b))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)

/-- The right action of `B` on `V ⊗_A B`, with `(x ⊗ b) · c = x ⊗ b * c`. -/
def rightAction : Extension V f →ₗ[ℝ] B →ₗ[ℝ] Extension V f :=
  lift V f (rightOnGenerators V f) (by
    intro x a b
    ext c
    change gen V f (V.act x a) (b * c) = gen V f x (f.hom a * b * c)
    rw [balance, mul_assoc])

theorem rightAction_gen (x : M) (b c : B) :
    rightAction V f (gen V f x b) c = gen V f x (b * c) := rfl

theorem rightAction_unit (z : Extension V f) : rightAction V f z 1 = z := by
  induction z using gen_induction V f with
  | one x b => rw [rightAction_gen, mul_one]
  | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv]

theorem rightAction_assoc (z : Extension V f) (b c : B) :
    rightAction V f (rightAction V f z b) c = rightAction V f z (b * c) := by
  induction z using gen_induction V f with
  | one x a => rw [rightAction_gen, rightAction_gen, rightAction_gen, mul_assoc]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

end GlobalResolutions.Kernel.Balanced
