module

public import GlobalResolutions.CECochainOperator
public import GlobalResolutions.CESignedCupDifferential

@[expose] public section

/-!
# The square before imposing either obstruction
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {b : Module.End ℝ (Split ℝ G)} {T : Split ℝ G →ₗ[ℝ] Module.End ℝ V}

theorem CoderivationLaw.preDifferential_action (hb : CoderivationLaw G (-1) b)
    (hT : CochainDegree G 1 T) (f : Split ℝ G →ₗ[ℝ] V) :
    preDifferential G b (cochainAction G T f) =
      cochainAction G (preDifferential G b T) f - cochainAction G T (preDifferential G b f) := by
  have he : preDifferential G b (cochainAction G T f) =
      cochainAction G (preDifferential G b T) f +
        cochainAction G (T.comp (weightSign G (-1))) (preDifferential G b f) :=
    hb.preDifferential_cup LinearMap.id T f
  rw [hT.sign, koszul_one, neg_one_smul, map_neg, LinearMap.neg_apply] at he
  exact he.trans (sub_eq_add_neg _ _).symm

/-- The two obstructions in the square of the CE operator are independent.
This formula holds on every real cochain. -/
theorem CoderivationLaw.ceOperator_sq (hb : CoderivationLaw G (-1) b)
    (hw : HasWeightShift G (-1) b) (hT : CochainDegree G 1 T)
    (f : Split ℝ G →ₗ[ℝ] V) :
    ceOperator G b T (ceOperator G b T f) =
      -(f.comp (b ^ 2)) + cochainAction G (cochainCurvature G b T) f := by
  rw [ceOperator_apply, ceOperator_apply, map_add, map_add, hw.preDifferential_sq,
    hb.preDifferential_action hT, cochainAction_comp, cochainCurvature, map_add,
    LinearMap.add_apply, add_assoc, ← add_assoc (_ - _), sub_add_cancel]

end GlobalResolutions.Kernel.CE
