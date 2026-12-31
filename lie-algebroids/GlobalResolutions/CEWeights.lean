module

public import GlobalResolutions.BalancedGrading
import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-!
# Independence of the weight spaces

A dilation by two distinguishes every pair of integer degrees. Each
homogeneous subspace lies in a corresponding eigenspace, even when
the grading has infinitely many nonzero parts.
-/

namespace GlobalResolutions.Kernel.CE

theorem weights_internal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (part : ℤ → Submodule ℝ V) (scale : V →ₗ[ℝ] V)
    (eigen : ∀ (d : ℤ) (x : V), x ∈ part d → scale x = (2 : ℝ) ^ d • x)
    (cover : (⨆ d, part d) = ⊤) : DirectSum.IsInternal part := by
  have hinj : Function.Injective (fun d : ℤ => (2 : ℝ) ^ d) :=
    (zpow_right_strictMono₀ (show (1 : ℝ) < 2 from one_lt_two)).injective
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ cover
  apply ((Module.End.eigenspaces_iSupIndep scale).comp hinj).mono
  intro d x hx
  exact Module.End.mem_eigenspace_iff.mpr (eigen d x hx)

end GlobalResolutions.Kernel.CE
