module

public import GlobalResolutions.CECochainSquare
public import GlobalResolutions.CECoderivationCounit
public import GlobalResolutions.CEFunctionCochain

@[expose] public section

/-!
# The square on functions detects the curvature
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {b : Module.End ℝ (Split ℝ G)} {T : Split ℝ G →ₗ[ℝ] Module.End ℝ V}

theorem CoderivationLaw.ceOperator_function (hb : CoderivationLaw G (-1) b)
    (hw : HasWeightShift G (-1) b) (T : Split ℝ G →ₗ[ℝ] Module.End ℝ V)
    (a : V) (z : Split ℝ G) :
    ceOperator G b T (functionCochain G a) z = T z a := by
  rw [ceOperator_apply, LinearMap.add_apply, preDifferential_apply, functionCochain_apply,
    hb.constantTerm_eq_zero hw, zero_smul, zero_add, cochainAction_eq, signedCup_function]
  rfl

/-- The coderivation square is invisible on functions. Thus this
test gives curvature even in the absence of any Jacobi identities. -/
theorem CoderivationLaw.ceOperator_sq_function (hb : CoderivationLaw G (-1) b)
    (hw : HasWeightShift G (-1) b) (hT : CochainDegree G 1 T)
    (a : V) (z : Split ℝ G) :
    ceOperator G b T (ceOperator G b T (functionCochain G a)) z =
      cochainCurvature G b T z a := by
  rw [hb.ceOperator_sq hw hT, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    functionCochain_apply, pow_two, mul_apply_eq_comp, hb.constantTerm_eq_zero hw, zero_smul,
    neg_zero, zero_add, cochainAction_eq, signedCup_function]
  rfl

theorem CoderivationLaw.sq_functions_iff (hb : CoderivationLaw G (-1) b)
    (hw : HasWeightShift G (-1) b) (hT : CochainDegree G 1 T) :
    (∀ a, ceOperator G b T (ceOperator G b T (functionCochain G a)) = 0) ↔
      cochainCurvature G b T = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro a
    rw [← hb.ceOperator_sq_function hw hT, h]
    rfl
  · intro h a
    apply LinearMap.ext
    intro z
    rw [hb.ceOperator_sq_function hw hT, h]
    rfl

end GlobalResolutions.Kernel.CE
