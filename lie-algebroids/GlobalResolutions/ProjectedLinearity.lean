module

public import GlobalResolutions.GaugeLeibniz

@[expose] public section

/-!
# Linearity on the closed simplex
-/

namespace GlobalResolutions.Kernel.Bar

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {t : Times p} {U V : Forms E R p}

theorem SmoothSliceAt.smul (h : SmoothSliceAt U x) (c : ℝ) :
    SmoothSliceAt (c • U) x := by
  have h' : SmoothForms Set.univ (changeParameter (fun _ : ℝ => x) (c • U)) :=
    fun d => (h.freeze d).smul c
  exact h'.slice (Set.mem_univ (0 : ℝ))

theorem SmoothSliceAt.sub (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) :
    SmoothSliceAt (U - V) x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ V]
  exact hu.add (hv.smul (-1))

theorem product_sub_left (m : ℤ) (U V W : Forms E R p) :
    product m (U - V) W = product m U W - product m V W := by
  funext d y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, Pi.sub_apply, sub_apply, sub_mul, smul_sub,
    Finset.sum_sub_distrib]

theorem product_add_right (m : ℤ) (U V W : Forms E R p) :
    product m U (V + W) = product m U V + product m U W := by
  funext d y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, Pi.add_apply, add_apply, mul_add, smul_add,
    Finset.sum_add_distrib]

theorem product_smul_right (m : ℤ) (U V : Forms E R p) (c : ℝ) :
    product m U (c • V) = c • product m U V := by
  funext d y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, Pi.smul_apply, smul_apply, mul_smul_comm,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => by
    rw [smul_comm c, smul_comm c]

theorem differential_smul (U : Forms E R p) (c : ℝ) (d : Fin (p + 1))
    (ht : t ∈ ordered p) :
    differential (c • U) d (x, t) = c • differential U d (x, t) := by
  cases d using Fin.cases with
  | zero => exact (smul_zero c).symm
  | succ i =>
    rw [differential_succ, differential_succ, exteriorDerivative, exteriorDerivative]
    exact extDerivWithin_smul c (fun s => U i.castSucc (x, s)) (uniqueDiffOn_ordered _ _ ht)

end GlobalResolutions.Kernel.Bar
