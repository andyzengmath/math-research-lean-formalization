import Hopf.NormalCalc

/-!
# The metric polynomial on the space of planes
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

abbrev Change := Motion × ℝ

/-- Insert the perturbation parameter after taking plane coordinates. -/
def polynomial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B C : Motion → F) (p : Change) : F :=
  A p.1 + p.2 • B p.1 + p.2 ^ 2 • C p.1

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A B C : Motion → F}

@[simp] theorem polynomial_zero (A B C : Motion → F) : polynomial A B C 0 = A 0 := by
  simp [polynomial]

theorem smooth_polynomial (ha : ContDiffAt ℝ ∞ A 0) (hb : ContDiffAt ℝ ∞ B 0)
    (hc : ContDiffAt ℝ ∞ C 0) : ContDiffAt ℝ ∞ (polynomial A B C) 0 := by
  have fst : ContDiffAt ℝ ∞ (@Prod.fst Motion ℝ) 0 := contDiffAt_fst
  have sm (Y : Motion → F) (h : ContDiffAt ℝ ∞ Y 0) :
      ContDiffAt ℝ ∞ (fun z : Change ↦ Y z.1) 0 :=
    h.comp (0 : Change) (f := Prod.fst) fst
  have snd : ContDiffAt ℝ ∞ (@Prod.snd Motion ℝ) 0 := contDiffAt_snd
  exact ((sm A ha).add (snd.smul (sm B hb))).add ((snd.pow 2).smul (sm C hc))

theorem diff_polynomial (ha : ContDiffAt ℝ ∞ A 0) (hb : ContDiffAt ℝ ∞ B 0)
    (hc : ContDiffAt ℝ ∞ C 0) (p : Change) :
    d p (polynomial A B C) 0 = d p.1 A 0 + p.2 • B 0 := by
  have aux (Y : Motion → F) (hY : ContDiffAt ℝ ∞ Y 0) :
      HasFDerivAt (fun z : Change ↦ Y z.1)
        ((fderiv ℝ Y 0).comp (ContinuousLinearMap.fst ℝ Motion ℝ)) 0 :=
    (hY.differentiableAt (by simp)).hasFDerivAt.comp (0 : Change) hasFDerivAt_fst
  have hs : HasFDerivAt (@Prod.snd Motion ℝ) (ContinuousLinearMap.snd ℝ Motion ℝ) 0 :=
    hasFDerivAt_snd
  have ht := ((aux A ha).add (hs.smul (aux B hb))).add ((hs.mul hs).smul (aux C hc))
  unfold polynomial
  simp only [pow_two]
  exact (DFunLike.congr_fun ht.fderiv p).trans (by simp [d])

end Hopf.Ambient.Normal
