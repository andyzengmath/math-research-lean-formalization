module

public import GlobalResolutions.BalancedTensor
public import GlobalResolutions.BalancedDifferential

@[expose] public section

/-!
# Descent of the signed tensor differential

The two ways to differentiate the balancing relation agree because the scalar
map commutes with the differentials, also on degree-zero elements.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [AddCommGroup M] [Module ℝ M]
  {α : RingGrade A} {β : RingGrade B}
  {V : Right α M} (f : ScalarMap α β)
  {d : Differential α} (D : Connection V d) (e : Differential β)

/-- The bilinear map `(x, b) ↦ D x ⊗ b + (-1) ^ |x| x ⊗ d b`, for a connection `D` on `V` and the
differential `d` of `B`. -/
def onPairs : M →ₗ[ℝ] B →ₗ[ℝ] Extension V f :=
  (gen V f).comp D.toLinearMap + ((gen V f).comp V.grade.parity).compl₂ e.toLinearMap

private theorem onPairs_of_mem {i : ℤ} {x : M} (hx : x ∈ V.grade.part i) (b : B) :
    onPairs f D e x b = gen V f (D.toLinearMap x) b +
      koszul i • gen V f x (e.toLinearMap b) := by
  change gen V f (D.toLinearMap x) b + gen V f (V.grade.parity x) (e.toLinearMap b) = _
  rw [V.grade.parity_of_mem hx, map_zsmul, LinearMap.smul_apply]

variable (h : f.Commutes d e)

include h in
theorem onPairs_balanced (x : M) (a : A) (b : B) :
    onPairs f D e (V.act x a) b = onPairs f D e x (f.hom a * b) := by
  induction x using V.grade.induction with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | hom i x hx =>
    induction a using α.grade.induction with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, add_mul, hu, hv]
    | hom j a ha =>
      rw [onPairs_of_mem f D e (V.act_mem hx ha), onPairs_of_mem f D e hx,
        D.leibniz hx, e.leibniz (f.preserves ha), ← h a]
      simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
        balance, smul_add, smul_smul, koszul_add, add_assoc]

/-- The operator on `V ⊗_A B` with `x ⊗ b ↦ D x ⊗ b + (-1) ^ |x| x ⊗ d b`. -/
def tensorD : Extension V f →ₗ[ℝ] Extension V f :=
  lift V f (onPairs f D e) (onPairs_balanced f D e h)

theorem tensorD_gen {i : ℤ} {x : M} (hx : x ∈ V.grade.part i) (b : B) :
    tensorD f D e h (gen V f x b) = gen V f (D.toLinearMap x) b +
      koszul i • gen V f x (e.toLinearMap b) :=
  onPairs_of_mem f D e hx b

end GlobalResolutions.Kernel.Balanced
