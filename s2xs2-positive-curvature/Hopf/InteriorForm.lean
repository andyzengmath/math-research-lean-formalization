import Hopf.SlopeHessian
import Hopf.AreaScreen

/-!
# Uniform coercivity of the interior slope form

On a closed interval of angular cosines strictly inside the two seams, the
slope form has a positive minimum over vectors of product norm one.
-/

namespace Hopf.Ambient.Deformation

open Cheeger Slope Set Metric

private noncomputable def slopeValue (z : ℝ × Four) : ℝ :=
  quadratic z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

private theorem slopeForm_continuousAt {X : Type*} [TopologicalSpace X] {z : X}
    {f a b : X → ℝ} (hf : ContinuousAt f z) (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    (lo : -1 < f z) (hi : f z < 1) :
    ContinuousAt (fun x ↦ Profile.slopeForm (f x) (a x) (b x)) z := by
  have hp : 0 < 3 + f z := by linarith
  have hm : 0 < 3 - f z := by linarith
  have h₁ : ContinuousAt (fun x ↦ Profile.q11 (f x)) z := by
    change ContinuousAt (fun x ↦ 3 * (81 - 48 * f x - (f x)^2) /
      (8 * (3 + f x) * (3 - f x)^2)) z
    fun_prop (disch := positivity)
  have h₂ : ContinuousAt (fun x ↦ Profile.q12 (f x)) z := by
    change ContinuousAt (fun x ↦ 3 * (15 - 7 * f x) / ((3 - f x) * (3 + f x)^2)) z
    fun_prop (disch := positivity)
  have h₃ : ContinuousAt (fun x ↦ Profile.q22 (f x)) z := by
    change ContinuousAt (fun x ↦ 24 * (3 - f x) / (3 + f x)^3) z
    fun_prop (disch := positivity)
  unfold Profile.slopeForm
  exact ((h₁.mul (ha.pow 2)).add (((continuousAt_const.mul h₂).mul ha).mul hb)).add
    (h₃.mul (hb.pow 2))

private theorem slopeValue_continuousAt {z : ℝ × Four} (lo : -1 < z.1) (hi : z.1 < 1) :
    ContinuousAt slopeValue z := by
  unfold slopeValue quadratic
  exact (slopeForm_continuousAt (by fun_prop) (by fun_prop) (by fun_prop) lo hi).add
    (slopeForm_continuousAt (by fun_prop) (by fun_prop) (by fun_prop) (by linarith) (by linarith))

private theorem slopeValue_pos {C : ℝ} {w : Four} (lo : -1 < C) (hi : C < 1)
    (hw : w ∈ sphere (0 : Four) 1) : 0 < slopeValue (C, w) := by
  obtain ⟨a, b, d, e⟩ := w
  apply lt_of_le_of_ne (quadratic_nonneg lo.le hi.le a b d e)
  intro h
  have hz := (quadratic_zero lo.le hi.le).mp h.symm
  simp only [ite_eq_right hi.ne, ite_eq_right lo.ne'] at hz
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hz
  exact ne_of_mem_sphere hw one_ne_zero rfl

/-- A common positive lower bound for the quadratic form, in the four-slope product norm. -/
theorem interior_form {c : ℝ} (hc : 0 ≤ c) (hu : c < 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ C : ℝ, |C| ≤ c → ∀ w : Four,
      m * ‖w‖^2 ≤ quadratic C w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  let K := Icc (-c) c ×ˢ sphere (0 : Four) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hne : K.Nonempty := by
    refine ⟨(0, 1, 0, 0, 0), ⟨by linarith, hc⟩, ?_⟩
    simp [Prod.norm_def]
  have hcont : ContinuousOn slopeValue K := by
    intro z hz
    obtain ⟨⟨lo, hi⟩, _⟩ := hz
    exact (slopeValue_continuousAt (by linarith) (by linarith)).continuousWithinAt
  obtain ⟨⟨C₀, w₀⟩, ⟨⟨lo, hi⟩, hw₀⟩, hmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨slopeValue (C₀, w₀), slopeValue_pos (by linarith) (by linarith) hw₀, ?_⟩
  intro C hC w
  by_cases hw : w = 0
  · subst w
    simp [quadratic, Profile.slopeForm]
  have hn := norm_ne_zero_iff.mpr hw
  have hs : ‖w‖⁻¹ • w ∈ sphere (0 : Four) 1 := by simp [norm_smul, hn]
  have hbound := isMinOn_iff.mp hmin (C, ‖w‖⁻¹ • w) ⟨abs_le.mp hC, hs⟩
  calc
    _ ≤ slopeValue (C, ‖w‖⁻¹ • w) * ‖w‖^2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = _ := by
      change quadratic C (‖w‖⁻¹ * w.1) (‖w‖⁻¹ * w.2.1) (‖w‖⁻¹ * w.2.2.1)
        (‖w‖⁻¹ * w.2.2.2) * ‖w‖^2 = _
      rw [quadratic_scale]
      field_simp [hn]

end Hopf.Ambient.Deformation
