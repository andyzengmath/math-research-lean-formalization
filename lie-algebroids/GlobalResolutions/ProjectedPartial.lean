module

public import GlobalResolutions.ProjectedImage

@[expose] public section

/-!
# Coordinate derivatives of relative forms

Differentiating the coefficient field in a simplex direction leaves its
ordinary degree unchanged. Each product term keeps its crossing sign.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

variable {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {p : ℕ}

/-- Differentiate each component within the simplex along coordinate i. -/
def partialForm (i : Fin p) (U : Forms E R p) : Forms E R p :=
  fun d z => fderivWithin ℝ (fun s => U d (z.1, s)) (ordered p) z.2 (Pi.single i (1 : ℝ))

private theorem weighted_sum {ι : Type*} [Fintype ι] {t w : Times p} (ht : t ∈ ordered p)
    {c : ι → ℝ} {A : ι → Times p → R} {f g : ι → R}
    (h : ∀ j, DifferentiableWithinAt ℝ (A j) (ordered p) t ∧
      fderivWithin ℝ (A j) (ordered p) t w = f j + g j) :
    DifferentiableWithinAt ℝ (fun s => ∑ j, c j • A j s) (ordered p) t ∧
      fderivWithin ℝ (fun s => ∑ j, c j • A j s) (ordered p) t w =
        (∑ j, c j • f j) + (∑ j, c j • g j) := by
  have hu := uniqueDiffOn_ordered p t ht
  have hd (j) := (h j).1.fun_const_smul (c j)
  refine ⟨DifferentiableWithinAt.fun_sum (fun j _ => hd j), ?_⟩
  rw [fderivWithin_fun_sum hu (fun j _ => hd j), sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderivWithin_fun_const_smul hu (h j).1, smul_apply, (h j).2, smul_add]

theorem partialForm_product {U V : Forms E R p} {x : E}
    (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) (i : Fin p) (m : ℤ) :
    EqOnSlice x (partialForm i (product m U V))
      (product m (partialForm i U) V + product m U (partialForm i V)) := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  have hd := uniqueDiffOn_ordered p t ht
  rw [partialForm, ← fderivWithin_continuousAlternatingMap_apply_const_apply hd
    ((hu.product hv m).differentiableWithinAt d ht) v]
  simp only [Pi.add_apply, add_apply, product_eval, wedge_shuffle, partialForm]
  refine (weighted_sum ht ?_).2
  intro s
  apply weighted_sum ht
  intro σ
  have h₁ := hu.differentiableWithinAt s.val.1 ht
  have h₂ := hv.differentiableWithinAt s.val.2 ht
  refine ⟨(h₁.continuousAlternatingMap_apply_const _).fun_mul
    (h₂.continuousAlternatingMap_apply_const _), ?_⟩
  rw [fderivWithin_fun_mul' hd (h₁.continuousAlternatingMap_apply_const _)
    (h₂.continuousAlternatingMap_apply_const _), add_apply, smul_apply, smul_apply,
    fderivWithin_continuousAlternatingMap_apply_const_apply hd h₁,
    fderivWithin_continuousAlternatingMap_apply_const_apply hd h₂, add_comm]
  rfl

end GlobalResolutions.Kernel.Bar.Projected
