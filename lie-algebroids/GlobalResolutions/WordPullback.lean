module

public import GlobalResolutions.StokesWord
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

@[expose] public section

/-!
# Differentiating a letter pulled back along the smooth path

Each letter uses its own time and the shared heights. The pullback
commutes with the exterior derivative on the whole parameter box,
including its corners.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d k : ℕ} {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Evaluate one letter of the regularized word on its assigned directions. -/
def smoothLetter (l : ℕ) (f : Coefficient E A d k) (x : E) (i : Fin N)
    (v : Fin k → Times N × Times d) (w : Times N × Times d) : A :=
  let u := affineSamples (smoothTheta l) 0 (sampleTimeL d) w i
  f (x, u.1) (fun j => u.2 (v j))

private def smoothSlot (d l : ℕ) (i : Fin N) (w : Times N × Times d) : Times (d + 1) :=
  (affineSamples (smoothTheta l) 0 (sampleTimeL d) w i).1

private theorem contDiff_smoothSlot (d l : ℕ) (i : Fin N) :
    ContDiff ℝ ∞ (smoothSlot d l i) :=
  (contDiff_smoothTheta d l).comp
    ((contDiff_const (c := (0 : ℝ × Times d))).add (sampleTimeL d i).contDiff)

private theorem mapsTo_smoothSlot (d l : ℕ) (i : Fin N) :
    MapsTo (smoothSlot d l i) (cube N ×ˢ cube d) (ordered (d + 1)) := by
  intro w hw
  simp only [smoothSlot, affineSamples, Pi.zero_apply, zero_add, sampleTimeL_apply]
  exact smoothTheta_mem_ordered l _ hw.2

private theorem closure_box {w : Times N × Times d} (hw : w ∈ cube N ×ˢ cube d) :
    w ∈ closure (interior (cube N ×ˢ cube d)) := by
  have hc (a : ℕ) : Convex ℝ (cube a) := convex_pi fun _ _ => convex_Icc _ _
  have hi (a : ℕ) : (interior (cube a)).Nonempty :=
    (Bar.interior_ordered_nonempty a).mono
      (interior_mono (show ordered a ⊆ cube a from fun _ h => h.1))
  have h : (interior (cube N ×ˢ cube d)).Nonempty := by
    rw [interior_prod_eq]
    exact (hi N).prod (hi d)
  rw [((hc N).prod (hc d)).closure_interior_eq_closure_of_nonempty_interior h]
  exact subset_closure hw

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : Coefficient E A d k} (hf : Bar.SmoothForm P f) (hx : x ∈ P)

include hf hx

theorem contDiffOn_smoothLetter (l : ℕ) (i : Fin N) (v : Fin k → Times N × Times d) :
    ContDiffOn ℝ ∞ (smoothLetter l f x i v) (cube N ×ˢ cube d) := by
  have hp := contDiff_smoothSlot d l i
  have hω : ContDiffOn ℝ ∞ (fun t => f (x, t)) (ordered (d + 1)) :=
    fun _ ht => hf.contDiffWithinAt hx ht
  have hv : ContDiffOn ℝ ∞ (fun w j => fderiv ℝ (smoothSlot d l i) w (v j))
      (cube N ×ˢ cube d) :=
    contDiffOn_pi.mpr fun _ =>
      (hp.fderiv_right (by simp)).contDiffOn.clm_apply contDiffOn_const
  exact (ContinuousAlternatingMap.cpolynomialOn_apply (s := univ)).contDiffOn.comp
    ((hω.comp hp.contDiffOn (mapsTo_smoothSlot d l i)).prodMk hv) (mapsTo_univ _ _)

/-- The signed sum of derivatives omitting one direction is the pullback of the
relative exterior derivative of the letter. -/
theorem derivative_smoothLetter (l : ℕ) (i : Fin N) (v : Fin (k + 1) → Times N × Times d)
    {w : Times N × Times d} (hw : w ∈ cube N ×ˢ cube d) :
    (∑ h : Fin (k + 1), (-1 : ℝ) ^ h.val •
      fderivWithin ℝ (smoothLetter l f x i (h.removeNth v)) (cube N ×ˢ cube d) w (v h)) =
      smoothLetter l (Bar.exteriorDerivative f) x i v w := by
  let s := cube N ×ˢ cube d
  let p := smoothSlot d l i
  let sourceForm := fun t => f (x, t)
  let pull := fun y => (sourceForm (p y)).compContinuousLinearMap (fderiv ℝ p y)
  have hs : UniqueDiffOn ℝ s := Stokes.uniqueDiffOn_box N d
  have hp : ContDiff ℝ ∞ p := contDiff_smoothSlot d l i
  have hm : MapsTo p s (ordered (d + 1)) := mapsTo_smoothSlot d l i
  have hω : DifferentiableWithinAt ℝ sourceForm (ordered (d + 1)) (p w) :=
    (hf.contDiffWithinAt hx (hm hw)).differentiableWithinAt (by simp)
  have hd := hp.differentiable (by simp)
  have hpull : DifferentiableWithinAt ℝ pull s w :=
    (hω.comp w (hd w).differentiableWithinAt hm).continuousAlternatingMapCompContinuousLinearMap
      (((hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w).differentiableWithinAt)
  have he : EqOn pull
      (fun y => (sourceForm (p y)).compContinuousLinearMap (fderivWithin ℝ p s y)) s :=
    fun y hy => congrArg (sourceForm (p y)).compContinuousLinearMap
      ((hd y).fderivWithin (hs y hy)).symm
  calc
    _ = extDerivWithin pull s w v := by
      simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
        using! (extDerivWithin_apply hpull (hs w hw) v).symm
    _ = _ := by
      rw [extDerivWithin_congr' he hw, extDerivWithin_pullback hω hp.contDiffAt.contDiffWithinAt
        (by simp) hs (closure_box hw) hw hm, (hd w).fderivWithin (hs w hw)]
      rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
