module

public import GlobalResolutions.BalancedTensorGrade
public import GlobalResolutions.BalancedBase

@[expose] public section

/-!
# The Koszul sign on a tensor product over degree-zero scalars

The two exponents in the balancing relation agree because every base scalar
has degree zero. This part uses only the grading of the scalar map.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [AddCommGroup M] [Module ℝ M]
  {α : RingGrade A} {β : RingGrade B}
  (V : Right α M) (f : ScalarMap α β)

def signOnPairs : M →ₗ[ℝ] B →ₗ[ℝ] Extension V f :=
  V.grade.liftPieces fun i =>
    (β.grade.liftPieces fun j => koszul (i * j) • (gen V f).flip).flip

theorem signOnPairs_of_mem {i j : ℤ} {x : M} {b : B} (hx : x ∈ V.grade.part i)
    (hb : b ∈ β.grade.part j) : signOnPairs V f x b = koszul (i * j) • gen V f x b := by
  rw [signOnPairs, V.grade.liftPieces_of_mem _ hx, LinearMap.flip_apply,
    β.grade.liftPieces_of_mem _ hb]
  rfl

variable (h0 : α.DegreeZero)

include h0 in
theorem signOnPairs_balanced (x : M) (a : A) (b : B) :
    signOnPairs V f (V.act x a) b = signOnPairs V f x (f.hom a * b) := by
  induction x using V.grade.induction with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | hom i x hx =>
    induction b using β.grade.induction with
    | add u v hu hv => rw [map_add, mul_add, map_add, hu, hv]
    | hom j b hb =>
      rw [signOnPairs_of_mem V f (V.act_mem hx (h0 a)) hb,
        signOnPairs_of_mem V f hx (β.mul_mem (f.preserves (h0 a)) hb),
        add_zero, zero_add, balance]

def twist : Extension V f ≃ₗ[ℝ] Extension V f :=
  LinearEquiv.ofInvolutive (lift V f (signOnPairs V f) (signOnPairs_balanced V f h0)) (by
    intro z
    induction z using (totalGrade V f).induction with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | hom n z hz =>
      refine grade_induction V f hz ?_ ?_
      · intro i j x b hx hb _
        rw [lift_gen, signOnPairs_of_mem V f hx hb, map_zsmul, lift_gen,
          signOnPairs_of_mem V f hx hb, smul_smul, koszul_sq, one_smul]
      · intro u v hu hv
        rw [map_add, map_add, hu, hv])

theorem twist_gen {i j : ℤ} {x : M} {b : B} (hx : x ∈ V.grade.part i)
    (hb : b ∈ β.grade.part j) :
    twist V f h0 (gen V f x b) = koszul (i * j) • gen V f x b :=
  signOnPairs_of_mem V f hx hb

end GlobalResolutions.Kernel.Balanced
