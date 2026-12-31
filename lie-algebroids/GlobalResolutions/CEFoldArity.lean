module

public import GlobalResolutions.CECogenerators
public import GlobalResolutions.CEFoldCoproduct
import Mathlib.Algebra.Module.Torsion.Field

@[expose] public section

/-!
# Arity eigenspaces of multiplication after the coproduct
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- Each power of two selects precisely its own arity. -/
theorem mul_coproduct_iff_arityProjection (k : ℕ) (z : Split ℝ G) :
    LinearMap.mul' ℝ (Split ℝ G) (coproduct G z) = (2 : ℝ) ^ k • z ↔
      arityProjection ℝ G k z = z := by
  let T := (LinearMap.mul' ℝ (Split ℝ G)).comp (coproduct G)
  have hT : ∀ w : List (Σ i, G i), T (wordValue ℝ w) =
      (2 : ℝ) ^ w.length • wordValue ℝ w := mul_coproduct_wordValue G
  change T z = (2 : ℝ) ^ k • z ↔ _
  rw [eq_iff_arityProjection ℝ G (T z), eq_iff_arityProjection ℝ G (arityProjection ℝ G k z)]
  refine forall_congr' fun j => ?_
  have h : (arityProjection ℝ G j).comp T = (2 : ℝ) ^ j • arityProjection ℝ G j := by
    apply word_ext ℝ G (Split ℝ G)
    intro w
    rw [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, arityProjection_word]
    split
    · rw [‹w.length = j›]
    · rw [smul_zero, smul_zero]
  have hj : arityProjection ℝ G j (T z) = (2 : ℝ) ^ j • arityProjection ℝ G j z :=
    LinearMap.congr_fun h z
  rw [hj, map_smul]
  by_cases he : j = k
  · rw [he, arityProjection_idempotent]
    exact iff_of_true rfl rfl
  · have hinj : Function.Injective (fun n : ℕ => (2 : ℝ) ^ n) :=
      (pow_right_strictMono₀ (show (1 : ℝ) < 2 from one_lt_two)).injective
    rw [arityProjection_orthogonal ℝ G he]
    constructor
    · intro hsmul
      by_contra hne
      exact he (hinj (smul_left_injective ℝ (Ne.symm hne) hsmul))
    · intro hz
      rw [← hz, smul_zero, smul_zero]

end GlobalResolutions.Kernel.CE
