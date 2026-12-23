import Hopf.CheegerNormalize

/-!
# A common probe for two frames

A pencil of probes stays invertible on the first frame near zero. Its determinant on
the second frame is a monic quadratic and cannot vanish on that whole neighborhood.
-/

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

theorem common_probe (x y : Frame ℝ) :
    ∃ L : Probe, minor L (columns x) ≠ 0 ∧ minor L (columns y) ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_probe x
  obtain ⟨B, hB⟩ := exists_probe y
  let P (s : ℝ) : Probe := A + s • B
  have hc : ContinuousAt (fun s ↦ minor (P s) (columns x)) 0 := by
    simp [P, minor]
    fun_prop
  have hx : minor A (columns x) ≠ 0 := by simp [calibrated_minor hA]
  have h₀ : minor (P 0) (columns x) ≠ 0 := by simpa [P] using hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_ne h₀)
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  by_contra! h
  have hz := h A hx
  have hp := h (P s) (hball (by simpa [Real.dist_eq, abs_of_pos hs] using hsr))
  have hn := h (P (-s)) (hball (by simpa [Real.dist_eq, abs_of_pos hs] using hsr))
  -- Adding the equations at ±s and subtracting twice the equation at zero gives 2s² = 0.
  simp [P, minor, columns, hB.1, hB.2] at hp hn hz
  nlinarith [sq_pos_of_pos hs]

end Hopf.Ambient.Cheeger.Parametric
