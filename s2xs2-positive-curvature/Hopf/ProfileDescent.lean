import Hopf.ProfileTube
import Hopf.ProfileEstimates

/-!
# Descent of the minimizing section under reversal
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube

variable {b r d : ℝ} {hb : Window directions b} {s : Motion} {t : ℝ}

theorem value_flip (hb : Window directions b) (z : Axes) {v : Four} (hv : ‖v‖ < b)
    (t : ℝ) :
    family directions (reverseAxis z) t (flipFour v) = family directions z t v := by
  have hu : ‖flipFour v‖ < b := (flipFour_norm v).trans_lt hv
  rw [project_curvature hb hu, project_curvature hb hv]
  exact congrArg (fun p ↦ 2 * Parametric.familySection t 0 p) (project_flip hb (z,v))

theorem section_flip (hm : Minimizer (data directions_normal hb) r d s)
    (z : Axes) (ht : |t| < d) :
    s (reverseAxis z) t = flipFour (s z t) := by
  have hw (y : Axes) : ‖flipFour (s y t)‖ < r :=
    (flipFour_norm _).trans_lt (hm.root y t ht).1
  have hv (y : Axes) : ‖s y t‖ < b := (hm.tube y ht (hm.root y t ht).1).2
  have h₁ := hm.growth (reverseAxis z) ht (hw z)
  have h₂ := hm.growth z ht (hw (reverseAxis z))
  rw [value_flip hb z (hv z)] at h₁
  have hf := value_flip hb (reverseAxis z) (hv (reverseAxis z)) t
  rw [reverse_twice] at hf
  rw [hf] at h₂
  have hr : 0 < r := hm.time.trans_le hm.size
  have hl := (le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _))).trans h₂
  have he := nonpos_of_add_le_right (h₁.trans hl)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero
    (le_antisymm (nonpos_of_mul_nonpos_right he hr) (sq_nonneg _))))).symm

theorem reduced_flip (hm : Minimizer (data directions_normal hb) r d s)
    (z : Axes) (ht : |t| < d) :
    reduced (family directions) s (reverseAxis z) t = reduced (family directions) s z t ∧
      project hb (reverseAxis z,s (reverseAxis z) t) = project hb (z,s z t) := by
  unfold reduced
  rw [section_flip hm z ht]
  exact ⟨value_flip hb z (hm.tube z ht (hm.root z t ht).1).2 t, project_flip hb (z,s z t)⟩

end Hopf.Ambient.Reduction
