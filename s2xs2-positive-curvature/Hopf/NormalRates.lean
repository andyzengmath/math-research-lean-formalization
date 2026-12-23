import Hopf.NormalCalc
import Hopf.NormalTrace

/-!
# Rates of the metric on an affine plane
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M : Tensor} {p : Space}

theorem diff_metric (hm : ContDiffAt ℝ ∞ M p) (h : Param →L[ℝ] Space) (a : Param) :
    d a (fun s ↦ M (p + h s)) 0 = fderiv ℝ M p (h a) := by
  have hM : DifferentiableAt ℝ M (p + h 0) := by
    rw [map_zero, add_zero]
    exact hm.differentiableAt (by simp)
  apply (d_chain (P := fun s ↦ p + h s) hM (h.differentiableAt.const_add p) a).trans
  rw [diff_shift, map_zero, add_zero]

theorem smooth_shift (hm : ContDiffAt ℝ ∞ M p) (h : Param →L[ℝ] Space) :
    ContDiffAt ℝ ∞ (fun s ↦ M (p + h s)) 0 := by
  exact (show ContDiffAt ℝ ∞ M (p + h 0) by simpa).comp 0
    (f := fun s ↦ p + h s) (contDiffAt_const.add h.contDiff.contDiffAt)

theorem diff_metric_entry (hm : ContDiffAt ℝ ∞ M p) (u v : Space)
    (h i j : Param →L[ℝ] Space) (a : Param) :
    d a (fun s ↦ M (p + h s) (u + i s) (v + j s)) 0 =
      fderiv ℝ M p (h a) u v + M p (i a) v + M p u (j a) := by
  have hM := (smooth_shift hm h).differentiableAt (by simp)
  have hi := i.differentiableAt (x := 0) |>.const_add u
  have hj := j.differentiableAt (x := 0) |>.const_add v
  rw [diff_apply (hM.clm_apply hi) hj, diff_apply hM hi, diff_metric hm, diff_shift, diff_shift]
  simp only [map_zero, add_zero, add_apply]
  ring

theorem mixed_metric_entry (hm : ContDiffAt ℝ ∞ M p) (u v : Space)
    (h i j : Param →L[ℝ] Space) (a b : Param) :
    d a (d b (fun s ↦ M (p + h s) (u + i s) (v + j s))) 0 =
      let A := M p
      let C := fderiv ℝ M p
      let R := fderiv ℝ (fderiv ℝ M) p
      R (h a) (h b) u v +
        C (h b) (i a) v + C (h b) u (j a) +
        C (h a) (i b) v + C (h a) u (j b) + A (i a) (j b) + A (i b) (j a) := by
  have hM := smooth_shift hm h
  have hi : ContDiffAt ℝ ∞ (fun s ↦ u + i s) 0 := contDiffAt_const.add i.contDiff.contDiffAt
  have hj : ContDiffAt ℝ ∞ (fun s ↦ v + j s) 0 := contDiffAt_const.add j.contDiff.contDiffAt
  have hd := hM.differentiableAt (by simp)
  have he := hi.differentiableAt (by simp)
  rw [mixed_apply (hM.clm_apply hi) hj, mixed_apply hM hi, diff_apply hd he, diff_apply hd he]
  simp only [mixed_shift hm, diff_metric hm, diff_shift, map_zero, add_zero, add_apply]
  simp [d]
  ring

variable {x : Param}

theorem diff_inducedEntry (hm : ContDiffAt ℝ ∞ M (hor x)) (c i j : Param) (a b : Motion) :
    d eU (fun s ↦ inducedEntry M c (combine a b s) i j x) 0 =
      firstEntry M (affine c a) i j x := by
  simp only [inducedEntry, graph_combine, side_combine, diff_metric_entry hm, combine_u,
    firstEntry, d_affine]

theorem mixed_inducedEntry (hm : ContDiffAt ℝ ∞ M (hor x)) (c i j : Param) (a b : Motion) :
    d eU (d eV (fun s ↦ inducedEntry M c (combine a b s) i j x)) 0 =
      bothEntry M (affine c a) (affine c b) i j x := by
  simp only [inducedEntry, graph_combine, side_combine, mixed_metric_entry hm, combine_u,
    combine_v, bothEntry, d_affine]

end Hopf.Ambient.Normal
