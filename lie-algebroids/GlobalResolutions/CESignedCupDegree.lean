module

public import GlobalResolutions.CECochainDegree
public import GlobalResolutions.CESignedCup
public import GlobalResolutions.CECoproductGrading

@[expose] public section

/-!
# Weight and signs for the bilinear convolution
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]

variable {G} {p q : ℤ} {f : Split ℝ G →ₗ[ℝ] E} {g : Split ℝ G →ₗ[ℝ] F}

theorem CochainDegree.cup (hf : CochainDegree G p f) (hg : CochainDegree G q g)
    (μ : E →ₗ[ℝ] F →ₗ[ℝ] H) :
    CochainDegree G (p + q) (signedCup G μ f g) := by
  intro d z hz h
  rw [signedCup_apply]
  refine tensorPart_induction (P := fun t => reversedEval μ f g t = 0)
    (coproduct_mem_tensorPart hz) ?_ ?_
  · intro i j x y hx hy he
    rw [reversedEval_tmul]
    by_cases hj : p = j
    · rw [hg hx (by omega), map_zero]
    · rw [hf hy hj, map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

/-- For a right cochain of degree q the tensor sign uses q and the
weight of the left subword, also for noncommutative operations. -/
theorem CochainDegree.signedCup_eq (hg : CochainDegree G q g)
    (μ : E →ₗ[ℝ] F →ₗ[ℝ] H) (f : Split ℝ G →ₗ[ℝ] E) (z : Split ℝ G) :
    signedCup G μ f g z =
      TensorProduct.lift μ (TensorProduct.map (f.comp (weightSign G q)) g (coproduct G z)) := by
  rw [signedCup, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  apply congrArg (TensorProduct.lift μ)
  induction coproduct G z using gradedTensor_induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul i j x y hx hy =>
    rw [signTensor_tmul G hx hy, map_zsmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.comp_apply, weightSign_apply G _ hx, map_zsmul,
      TensorProduct.smul_tmul']
    by_cases hj : q = j
    · rw [hj, mul_comm i]
    · simp only [hg hy hj, TensorProduct.tmul_zero]

end GlobalResolutions.Kernel.CE
