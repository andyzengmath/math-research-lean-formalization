module

public import GlobalResolutions.CECoderivation
public import GlobalResolutions.CECoproductGrading
public import GlobalResolutions.CECounit
import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public section

/-!
# Projection and weight of the coderivation lift

Only cuts with empty right word contribute to the cogenerator projection.
The right counit identity then recovers the prescribed component.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-- A linear factor already contributes one letter, so only the constant
term of the second factor contributes to the projection. -/
theorem cogeneratorProjection_linearPart_mul (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (v : ⨁ i, G i) (z : Split A G) :
    cogeneratorProjection A G (linearPart A G v * z) = constantTerm A G z • v := by
  induction z using word_induction A G with
  | smul a hz => rw [mul_smul_comm, map_smul, hz, map_smul, smul_assoc]
  | add hx hy => rw [mul_add, map_add, hx, hy, map_add, add_smul]
  | words w =>
    rcases w with _ | ⟨⟨i, x⟩, w⟩
    · rw [wordValue_nil, mul_one, cogeneratorProjection_linearPart, map_one, one_smul]
    rw [wordValue_cons, map_mul (constantTerm A G), constantTerm_symbol, zero_mul, zero_smul]
    apply linearPart_injective A G
    rw [linearPart_cogeneratorProjection, map_zero]
    induction v using DirectSum.induction_on with
    | zero => rw [map_zero, zero_mul, map_zero]
    | of j y =>
      rw [linearPart_of, ← wordValue_cons, ← wordValue_cons, arityProjection_word,
        ite_eq_right (by simp)]
    | add u v hu hv => rw [map_add, add_mul, map_add, hu, hv, add_zero]

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
    (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))

/-- The lift recovers the component on every input, including the empty word. -/
theorem cogeneratorProjection_coderivationLift (z : Split ℝ G) :
    cogeneratorProjection ℝ G (coderivationLift G F z) = F z := by
  have aux (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
      cogeneratorProjection ℝ G (insertComponent G F t) =
        F (TensorProduct.rid ℝ (Split ℝ G)
          ((constantTerm ℝ G).toLinearMap.lTensor (Split ℝ G) t)) := by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      rw [insertComponent_tmul, cogeneratorProjection_linearPart_mul,
        LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, map_smul]
  rw [coderivationLift, LinearMap.comp_apply, aux, lTensor_constantTerm_coproduct,
    TensorProduct.rid_tmul, one_smul]

/-- Inserting a homogeneous component shifts the total weight by its degree. -/
theorem hasWeightShift_coderivationLift {a : ℤ}
    (hF : HasWeightShift G a ((linearPart ℝ G).comp F)) :
    HasWeightShift G a (coderivationLift G F) := by
  intro d z hz
  refine tensorPart_induction
    (P := fun t => Homogeneous ℝ G (d + a) (insertComponent G F t))
    (coproduct_mem_tensorPart hz) ?_ ?_
  · intro i j x y hx hy he
    rw [insertComponent_tmul, ← he, add_right_comm i j a]
    exact (hF hx).mul hy
  · intro u v hu hv
    rw [map_add]
    exact hu.add hv

end GlobalResolutions.Kernel.CE
