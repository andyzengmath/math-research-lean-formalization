module

public import GlobalResolutions.BarDifferentialPieces
public import GlobalResolutions.BarProductGrading

@[expose] public section

/-!
# Matrix shifts under relative differentiation

A forbidden matrix entry vanishes on the entire closed simplex at the
fixed parameter. Its derivative within that simplex is zero, including at
the faces. Raising the form degree preserves the internal degree.
-/

open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {n : Type*} [Fintype n] {p k : ℕ}
    {obj : n → Fin (k + 1)} {grade : n → ℤ} {s m : ℤ}

private theorem derivative_mem_shift {g : Times p → Matrix n n ℝ} {z : Times p}
    (hz : z ∈ ordered p) (hd : DifferentiableWithinAt ℝ g (ordered p) z)
    (hg : ∀ y ∈ ordered p, g y ∈ shift obj grade s m) (v : Times p) :
    fderivWithin ℝ g (ordered p) z v ∈ shift obj grade s m := by
  intro r c h
  by_contra hm
  let e : Matrix n n ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ r c)
  have he : Set.EqOn (e ∘ g) 0 (ordered p) := by
    intro y hy
    change g y r c = 0
    by_contra h'
    exact hm (hg y hy r c h')
  apply h
  change (e.comp (fderivWithin ℝ g (ordered p) z)) v = 0
  rw [← e.fderivWithin_comp_left hd (uniqueDiffOn_ordered p z hz),
    fderivWithin_congr' he hz, fderivWithin_zero]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {f : Forms E (Matrix n n ℝ) p} {x : E}

theorem HasShift.differentialPiece (hf : HasShift obj grade s m f x)
    (hs : SmoothForms P f) (hx : x ∈ P) (a : Fin (p + 1)) :
    HasShift obj grade s (m + 1) (differentialPiece f a) x := by
  intro c z hz v
  by_cases h : a.val + 1 = c.val
  · have he : m + 1 - c.val = m - a.val := by omega
    rw [differentialPiece_apply f a c h, (hs a).exteriorDerivative_apply hx hz, he]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ ?_
    have hd := ((hs a).contDiffWithinAt hx hz).differentiableWithinAt (by simp)
    exact derivative_mem_shift hz (hd.continuousAlternatingMap_apply_const _)
      (fun y hy => hf a y hy _) _
  · rw [differentialPiece_off f a c h]
    exact Submodule.zero_mem _

theorem HasShift.differential (hf : HasShift obj grade s m f x)
    (hs : SmoothForms P f) (hx : x ∈ P) :
    HasShift obj grade s (m + 1) (differential f) x := by
  intro c z hz v
  rw [differential_eq_sum, Finset.sum_apply, Finset.sum_apply, sum_apply]
  exact Submodule.sum_mem _ fun a _ => hf.differentialPiece hs hx a c z hz v

end GlobalResolutions.Kernel.Bar
