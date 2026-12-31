module

public import GlobalResolutions.CECochainAction
public import GlobalResolutions.CECochainPrecomposition

@[expose] public section

/-!
# The operator and its curvature on real cochains
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.End ℝ (Split ℝ G)) (T : Split ℝ G →ₗ[ℝ] Module.End ℝ V)

/-- The CE operator on real cochains, before any multilinearity over
the coefficient algebra or square-zero condition is imposed. -/
def ceOperator : Module.End ℝ (Split ℝ G →ₗ[ℝ] V) :=
  preDifferential G b + cochainAction G T

theorem ceOperator_apply (f : Split ℝ G →ₗ[ℝ] V) :
    ceOperator G b T f = preDifferential G b f + cochainAction G T f := rfl

/-- Here the coefficient product is composition. -/
def cochainCurvature : Split ℝ G →ₗ[ℝ] Module.End ℝ V :=
  preDifferential G b T + signedConvolution (Module.End ℝ V) G T T

variable {G b T} {p : ℤ} {f : Split ℝ G →ₗ[ℝ] V}

theorem CochainDegree.ceOperator (hf : CochainDegree G p f) (hT : CochainDegree G 1 T)
    (hb : HasWeightShift G (-1) b) :
    CochainDegree G (p + 1) (CE.ceOperator G b T f) := by
  refine (hf.preDifferential hb).add ?_
  rw [add_comm p]
  exact hT.action hf

/-- The formula on degree p cochains, with the sign on precomposition. -/
theorem CochainDegree.ceOperator_eq (hf : CochainDegree G p f)
    (hb : HasWeightShift G (-1) b) (T : Split ℝ G →ₗ[ℝ] Module.End ℝ V) :
    CE.ceOperator G b T f = koszul (p + 1) • f.comp b + cochainAction G T f := by
  rw [ceOperator_apply, hf.preDifferential_eq hb]

theorem CochainDegree.curvature (hT : CochainDegree G 1 T)
    (hb : HasWeightShift G (-1) b) :
    CochainDegree G 2 (cochainCurvature G b T) :=
  (hT.preDifferential hb).add (hT.cup hT (LinearMap.mul ℝ (Module.End ℝ V)))

theorem CochainDegree.curvature_eq (hT : CochainDegree G 1 T)
    (hb : HasWeightShift G (-1) b) :
    cochainCurvature G b T = T.comp b + signedConvolution (Module.End ℝ V) G T T := by
  rw [cochainCurvature, hT.preDifferential_eq hb, koszul_add_one, koszul_one, neg_neg, one_smul]

end GlobalResolutions.Kernel.CE
