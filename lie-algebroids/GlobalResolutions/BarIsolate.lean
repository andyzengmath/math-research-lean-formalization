module

public import GlobalResolutions.BarSimplexDifferential
public import GlobalResolutions.BarOperation

@[expose] public section

/-!
# A single degree through a change of dimension

Keeping an ordinary degree commutes with pullback. One can therefore
apply the product and exterior derivative comparisons separately to
each chosen pair or input degree in the bar equation.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} {p q : ℕ}

section Additive

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Keep degree `a`, using the same index even when the simplex dimension changes. -/
def isolate (f : Forms E A p) (a : ℕ) : Forms E A p :=
  fun b => if b.val = a then f b else 0

theorem SmoothForms.isolate [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {f : Forms E A p} (hf : SmoothForms P f) (a : ℕ) :
    SmoothForms P (isolate f a) := by
  intro b
  rw [Bar.isolate]
  split
  · exact hf b
  · exact smoothForm_zero

theorem SimplexMap.pull_isolate (σ : SimplexMap p q) (f : Forms E A p) (a : ℕ) :
    σ.pull (isolate f a) = isolate (σ.pull f) a := by
  funext b
  have he : formComponent (isolate f a) b.val =
      if b.val = a then formComponent f b.val else 0 := by
    apply formComponent_eq
    intro hb
    rw [isolate, formComponent, dite_eq_left hb]
  change σ.pullForm (formComponent (isolate f a) b.val) =
    if b.val = a then σ.pullForm (formComponent f b.val) else 0
  rw [he]
  split
  · rfl
  · funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

theorem differentialPiece_eq_isolate (f : Forms E A p) (a : Fin (p + 1)) :
    differentialPiece f a = differential (isolate f a.val) := by
  funext b
  cases b using Fin.cases with
  | zero => rw [differentialPiece_zero, differential_zero]
  | succ i =>
    rw [differential_succ, isolate]
    by_cases h : i.castSucc = a
    · subst a
      rw [ite_eq_left rfl]
      exact differentialPiece_degree f i.castSucc i.isLt
    · have hi : i.castSucc.val ≠ a.val := fun e => h (Fin.ext e)
      rw [ite_eq_right hi, differentialPiece_off f a i.succ (fun e => hi (Nat.succ.inj e).symm)]
      funext y
      simp only [exteriorDerivative, extDerivWithin, Pi.zero_apply, fderivWithin_const_apply,
        ContinuousAlternatingMap.alternatizeUncurryFin, map_zero]

end Additive

variable [NormedRing A] [NormedAlgebra ℝ A]

theorem productPiece_eq_isolate (m : ℤ) (f g : Forms E A p)
    (s : Fin (p + 1) × Fin (p + 1)) :
    productPiece m f g s = product m (isolate f s.1.val) (isolate g s.2.val) := by
  rw [product_eq_sum, Fintype.sum_eq_single s]
  · funext c
    simp [productPiece, isolate]
  · intro t ht
    funext c
    by_cases h : t.1.val + t.2.val = c.val
    · funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rw [productPiece_apply m _ _ t c h, wedge_apply]
      by_cases h₁ : t.1.val = s.1.val
      · have h₂ : t.2.val ≠ s.2.val := fun e => ht (Prod.ext (Fin.ext h₁) (Fin.ext e))
        simp [isolate, h₂]
      · simp [isolate, h₁]
    · exact productPiece_off _ _ _ _ _ h

end GlobalResolutions.Kernel.Bar
