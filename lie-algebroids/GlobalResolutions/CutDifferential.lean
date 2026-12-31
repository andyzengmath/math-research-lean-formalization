module

public import GlobalResolutions.CutHeightSum
public import GlobalResolutions.CutOuterIntegrals

@[expose] public section

/-!
# The two extreme cuts complete the simplicial differential

The first and last cuts can contribute at the same height when m = 0.
The split below indexes them by the two different time cuts.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

def omittedIntegral (v : Fin (m + 3)) : A :=
  wordIntegral (fun i => (Bar.Face.omitVertex v).pullForm (f i)) x

/-- Alternating sum over all faces of the (m+2)-simplex. -/
def fullDifferential : A :=
  ∑ v : Fin (m + 3), (-1 : ℝ) ^ v.val • omittedIntegral f x v

theorem fullDifferential_eq :
    fullDifferential f x = omittedIntegral f x 0 + innerFaces f x +
      (-1 : ℝ) ^ (m + 2) • omittedIntegral f x (Fin.last (m + 2)) := by
  rw [fullDifferential, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.val_zero, pow_zero,
    one_smul, Fin.succ_last, Fin.val_last, ← add_assoc]
  rfl

variable [CompleteSpace A]

theorem heightSum_initial : heightSum f x 0 = omittedIntegral f x 0 := by
  rw [heightSum_single f x 0 0 (fun _ h => upperProduct_first f 0 x h),
    Fin.val_zero, pow_zero, one_smul, signed_initial_product]
  rfl

theorem heightSum_final :
    heightSum f x (Fin.last (n + 1)) =
      (-1 : ℝ) ^ (m + 2) • omittedIntegral f x (Fin.last (m + 2)) := by
  rw [heightSum_single f x _ (Fin.last m) (fun _ h => upperProduct_last f 0 x h),
    Fin.val_last, signed_final_product]
  norm_num [omittedIntegral, pow_add]

theorem inner_add_upperCuts [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) :
    innerFaces f x + upperCuts f x =
      fullDifferential f x + ∑ i : Fin n, heightSum f x i.succ.castSucc := by
  rw [upperCuts_eq_heightSum f x hf hx, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    Fin.succ_last, heightSum_initial, heightSum_final, fullDifferential_eq]
  simp only [Fin.castSucc_succ]
  ac_rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
