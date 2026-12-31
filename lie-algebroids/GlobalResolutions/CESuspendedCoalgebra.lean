module

public import GlobalResolutions.CECoassociative
public import GlobalResolutions.CECounit
public import Mathlib.RingTheory.Coalgebra.Basic

@[expose] public section

/-!
# The coaugmented real coalgebra of suspended inputs
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- The signed unshuffle coalgebra of the suspended module, including the empty word. -/
abbrev suspendedCoalgebra : Coalgebra ℝ (Split ℝ G) where
  comul := coproduct G
  counit := (constantTerm ℝ G).toLinearMap
  coassoc := LinearMap.ext (coproduct_coassoc G)
  rTensor_counit_comp_comul := LinearMap.ext (rTensor_constantTerm_coproduct G)
  lTensor_counit_comp_comul := LinearMap.ext (lTensor_constantTerm_coproduct G)

/-- Scalar inclusion is the coaugmentation. -/
theorem coaugmentation_counit (a : ℝ) :
    constantTerm ℝ G (algebraMap ℝ (Split ℝ G) a) = a :=
  (constantTerm ℝ G).commutes a

theorem coproduct_coaugmentation (a : ℝ) :
    coproduct G (algebraMap ℝ (Split ℝ G) a) =
      algebraMap ℝ (Split ℝ G) a ⊗ₜ[ℝ] (1 : Split ℝ G) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, coproduct_one, TensorProduct.smul_tmul']

end GlobalResolutions.Kernel.CE
