module

public import GlobalResolutions.BalancedRight
public import GlobalResolutions.BalancedDescent

@[expose] public section

/-!
# The flat right connection on the extended module

In the square, differentiating the first factor changes the sign on the
second term. The target Leibniz rule gives the total-degree sign.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [AddCommGroup M] [Module ℝ M]
  {α : RingGrade A} {β : RingGrade B}
  {V : Right α M} (f : ScalarMap α β)
  {d : Differential α} (D : Connection V d) (e : Differential β) (h : f.Commutes d e)

theorem tensorD_square (z : Extension V f) :
    tensorD f D e h (tensorD f D e h z) = 0 := by
  induction z using gen_induction V f with
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | one x b =>
    induction x using V.grade.induction with
    | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, map_add, hu, hv, add_zero]
    | hom i x hx =>
      rw [tensorD_gen f D e h hx, map_add, map_zsmul, tensorD_gen f D e h (D.degree hx),
        tensorD_gen f D e h hx, D.square, e.square]
      simp

theorem tensorD_degree {i : ℤ} {z : Extension V f} (hz : z ∈ (totalGrade V f).part i) :
    tensorD f D e h z ∈ (totalGrade V f).part (i + 1) := by
  refine grade_induction V f hz ?_ ?_
  · intro j k x b hx hb hjk
    rw [tensorD_gen f D e h hx, ← hjk]
    apply add_mem
    · rw [add_right_comm]
      exact gen_mem V f (D.degree hx) hb
    · rw [add_assoc]
      exact Submodule.smul_of_tower_mem _ _ (gen_mem V f hx (e.degree hb))
  · intro u v hu hv
    rw [map_add]
    exact add_mem hu hv

theorem tensorD_leibniz {i : ℤ} {z : Extension V f} (hz : z ∈ (totalGrade V f).part i)
    (c : B) :
    tensorD f D e h ((extend V f).act z c) = (extend V f).act (tensorD f D e h z) c +
      koszul i • (extend V f).act z (e.toLinearMap c) := by
  refine grade_induction V f hz ?_ ?_
  · intro j k x b hx hb hjk
    rw [extend_act_gen, tensorD_gen f D e h hx, tensorD_gen f D e h hx, e.leibniz hb, ← hjk]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      extend_act_gen, koszul_add, smul_add, smul_smul, add_assoc]
  · intro u v hu hv
    simp only [map_add, LinearMap.add_apply, hu, hv, smul_add]
    exact add_add_add_comm _ _ _ _

/-- The flat connection on `V ⊗_A B` which is induced by a flat connection `D` on `V`. -/
def extendConnection : Connection (extend V f) e where
  toLinearMap := tensorD f D e h
  degree := tensorD_degree f D e h
  square := tensorD_square f D e h
  leibniz := tensorD_leibniz f D e h

theorem extendConnection_gen {i : ℤ} {x : M} (hx : x ∈ V.grade.part i) (b : B) :
    (extendConnection f D e h).toLinearMap (gen V f x b) =
      gen V f (D.toLinearMap x) b + koszul i • gen V f x (e.toLinearMap b) :=
  tensorD_gen f D e h hx b

end GlobalResolutions.Kernel.Balanced
