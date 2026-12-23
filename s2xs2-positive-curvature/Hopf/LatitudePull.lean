import Hopf.LatitudeChart
import Hopf.SurfaceForms
import Hopf.SurfaceEntry

/-!
# Pullback of the first-kind Christoffel symbols
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space hor ver)

def pull (A : E → Form) (y : Space) : Normal.Metric :=
  (((A (chart y)).comp (fderiv ℝ chart y)).flip.comp (fderiv ℝ chart y)).flip

theorem pull_apply (A : E → Form) (y i j : Space) :
    pull A y i j = A (chart y) (d i chart y) (d j chart y) := rfl

variable {A : E → Form} {y : Space}

theorem smooth_pull (ha : ContDiffAt ℝ ∞ A (chart y)) : ContDiffAt ℝ ∞ (pull A) y := by
  have a := ha.comp y (smooth_chart y)
  have b : ContDiffAt ℝ ∞ (fderiv ℝ chart) y :=
    (smooth_chart y).fderiv_right (by simp)
  apply smooth_operator
  apply smooth_operator
  exact (a.fst'.fst'.clm_apply (b.fst'.fst'.clm_apply contDiffAt_snd.fst')).clm_apply
    (b.fst'.fst'.clm_apply contDiffAt_snd)

theorem pull_sym (hs : Symmetric (A (chart y))) : Normal.sym (pull A y) :=
  fun i j ↦ hs (d i chart y) (d j chart y)

theorem pull_derivative (ha : ContDiffAt ℝ ∞ A (chart y)) (w i j : Space) :
    fderiv ℝ (pull A) y w i j =
      fderiv ℝ A (chart y) (d w chart y) (d i chart y) (d j chart y) +
      A (chart y) (d w (d i chart) y) (d j chart y) +
      A (chart y) (d i chart y) (d w (d j chart) y) := by
  have h := (smooth_pull ha).differentiableAt (by simp)
  have e := (h.hasFDerivAt.clm_apply (hasFDerivAt_const i y)).clm_apply
    (hasFDerivAt_const j y)
  have hc := smooth_chart y
  have de : d w (fun z ↦ (A ∘ chart) z (d i chart z) (d j chart z)) y =
      fderiv ℝ (pull A) y w i j := by
    change fderiv ℝ (fun z ↦ pull A z i j) y w = _
    rw [e.fderiv]
    simp
  rw [← de, d_pair ((ha.comp y hc).differentiableAt (by simp))
    ((smooth_d hc i).differentiableAt (by simp)) ((smooth_d hc j).differentiableAt (by simp)),
    d_chain (ha.differentiableAt (by simp)) (hc.differentiableAt (by simp))]
  rfl

theorem pull_lower (ha : ContDiffAt ℝ ∞ A (chart y)) (hs : Symmetric (A (chart y)))
    (i j n : Space) :
    Normal.lowered i j (fderiv ℝ (pull A) y) n =
      A (chart y) (d i (d j chart) y) (d n chart y) +
      lower (fderiv ℝ A (chart y)) (d i chart y) (d j chart y) (d n chart y) := by
  rw [Normal.lowered_apply, lower_apply, pull_derivative ha, pull_derivative ha,
    pull_derivative ha, d_comm (smooth_chart y) j i, d_comm (smooth_chart y) n i,
    d_comm (smooth_chart y) n j, hs (d j chart y) (d i (d n chart) y)]
  ring

end Hopf.Ambient.Latitude
