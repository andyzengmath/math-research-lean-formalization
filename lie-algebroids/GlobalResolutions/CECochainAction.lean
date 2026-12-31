module

public import GlobalResolutions.CESignedCupBilinear
public import GlobalResolutions.CESignedCupIteration
public import GlobalResolutions.CESignedCupDegree

@[expose] public section

/-!
# Action of cochains with values in real endomorphisms
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coefficients act by evaluation. Composition of endomorphisms is
in the same order as multiplication in the convolution algebra. -/
def cochainAction :
    (Split ℝ G →ₗ[ℝ] Module.End ℝ V) →ₗ[ℝ] Module.End ℝ (Split ℝ G →ₗ[ℝ] V) :=
  cupBilinear G LinearMap.id

theorem cochainAction_eq (T : Split ℝ G →ₗ[ℝ] Module.End ℝ V)
    (f : Split ℝ G →ₗ[ℝ] V) :
    cochainAction G T f = signedCup G LinearMap.id T f := rfl

theorem cochainAction_comp (T S : Split ℝ G →ₗ[ℝ] Module.End ℝ V)
    (f : Split ℝ G →ₗ[ℝ] V) :
    cochainAction G T (cochainAction G S f) =
      cochainAction G (signedConvolution (Module.End ℝ V) G T S) f := by
  apply LinearMap.ext
  intro z
  rw [cochainAction_eq, cochainAction_eq, cochainAction_eq, ← signedCup_mul,
    signedCup_right_nested, signedCup_left_nested, ← coproduct_coassoc]
  induction (coproduct G).rTensor (Split ℝ G) (coproduct G z) using
      TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul t w =>
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul x y =>
      rw [TensorProduct.assoc_tmul, reversedEval_tmul, reversedEval_tmul,
        reversedEval_tmul, reversedEval_tmul]
      rfl

variable {G} {p q : ℤ} {T : Split ℝ G →ₗ[ℝ] Module.End ℝ V}
    {f : Split ℝ G →ₗ[ℝ] V}

theorem CochainDegree.action (hT : CochainDegree G p T) (hf : CochainDegree G q f) :
    CochainDegree G (p + q) (cochainAction G T f) :=
  hT.cup hf LinearMap.id

end GlobalResolutions.Kernel.CE
