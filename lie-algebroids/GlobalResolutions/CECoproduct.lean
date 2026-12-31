module

public import GlobalResolutions.CECutAction
public import GlobalResolutions.CESignedAction

@[expose] public section

/-!
# The real coproduct on the signed symmetric quotient
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem cutAction_signed_real (i j : ℕ) (x : G i) (y : G j)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    cutAction G i x (cutAction G j y t) =
      (koszul (degree i * degree j) : ℝ) • cutAction G j y (cutAction G i x t) :=
  (cutAction_signed G i j x y t).trans
    (Int.cast_smul_eq_zsmul ℝ (koszul (degree i * degree j))
      (cutAction G j y (cutAction G i x t))).symm

/-- Extend the signed action from letters and evaluate at the cut of the empty word. -/
def coproduct : Split ℝ G →ₗ[ℝ] Split ℝ G ⊗[ℝ] Split ℝ G :=
  orbit G (M := Split ℝ G ⊗[ℝ] Split ℝ G) (cutAction G) (cutAction_signed_real G)
    ((1 : Split ℝ G) ⊗ₜ[ℝ] (1 : Split ℝ G))

@[simp] theorem coproduct_one :
    coproduct G 1 = (1 : Split ℝ G) ⊗ₜ[ℝ] (1 : Split ℝ G) :=
  orbit_one G _ _ _

theorem coproduct_cons (i : ℕ) (x : G i) (z : Split ℝ G) :
    coproduct G (symbol ℝ G i x * z) = cutAction G i x (coproduct G z) :=
  orbit_cons G (M := Split ℝ G ⊗[ℝ] Split ℝ G) (cutAction G) (cutAction_signed_real G)
    ((1 : Split ℝ G) ⊗ₜ[ℝ] (1 : Split ℝ G)) i x z

theorem coproduct_symbol (i : ℕ) (x : G i) :
    coproduct G (symbol ℝ G i x) =
      symbol ℝ G i x ⊗ₜ[ℝ] (1 : Split ℝ G) + (1 : Split ℝ G) ⊗ₜ[ℝ] symbol ℝ G i x := by
  simpa only [mul_one, coproduct_one, cutAction_tmul, weightSign_one] using
    coproduct_cons G i x 1

end GlobalResolutions.Kernel.CE
