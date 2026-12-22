module

public import Submersion.Factorization.ScalarAux.Cutoff
public import Submersion.Factorization.Density.Mollify

/-!
# A parameterized smoothing that fixes smooth germs at the zeros
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

open Density

variable {v : ℝ → ℂ} {φ : ℝ → ℝ} {m : ℕ} {x e : ℝ}

def blur (v : ℝ → ℂ) (e x : ℝ) : ℂ :=
  Complex.ofReal (average (Complex.reCLM ∘ v) e x) +
    Complex.ofReal (average (Complex.imCLM ∘ v) e x) * Complex.I

theorem blur_zero (v : ℝ → ℂ) (x : ℝ) : blur v 0 x = v x := by
  simp [blur, average_zero]

theorem blur_joint (s : ContDiff ℝ m v) :
    ContDiff ℝ m (fun q : ℝ × ℝ ↦ blur v q.1 q.2) := by
  have real := average_joint (Complex.reCLM.contDiff.comp s)
  have imag := average_joint (Complex.imCLM.contDiff.comp s)
  exact (Complex.ofRealCLM.contDiff.comp real).add
    ((Complex.ofRealCLM.contDiff.comp imag).mul contDiff_const)

theorem blur_smooth (s : Continuous v) (ne : e ≠ 0) : ContDiff ℝ ∞ (blur v e) := by
  have real := average_smooth (Complex.reCLM.continuous.comp s) ne
  have imag := average_smooth (Complex.imCLM.continuous.comp s) ne
  exact (Complex.ofRealCLM.contDiff.comp real).add
    ((Complex.ofRealCLM.contDiff.comp imag).mul contDiff_const)

def blend (v : ℝ → ℂ) (φ : ℝ → ℝ) (e x : ℝ) :=
  φ x • v x + (1 - φ x) • blur v e x

theorem blend_zero (v : ℝ → ℂ) (φ : ℝ → ℝ) (x : ℝ) : blend v φ 0 x = v x := by
  rw [blend, blur_zero, ← add_smul, add_sub_cancel, one_smul]

theorem blend_joint (s : ContDiff ℝ m v) (a : ContDiff ℝ ∞ φ) :
    ContDiff ℝ m (fun q : ℝ × ℝ ↦ blend v φ q.1 q.2) := by
  have b : ContDiff ℝ m (fun q : ℝ × ℝ ↦ φ q.2) := (a.of_le (by simp)).comp contDiff_snd
  exact (b.smul (s.comp contDiff_snd)).add ((contDiff_const.sub b).smul (blur_joint s))

theorem blend_smooth (s : Continuous v) (a : ContDiff ℝ ∞ φ)
    (b : ContDiff ℝ ∞ (φ • v)) (ne : e ≠ 0) : ContDiff ℝ ∞ (blend v φ e) :=
  b.add ((contDiff_const.sub a).smul (blur_smooth s ne))

def project (a d : ℂ) : ℂ := if d = 0 then a else (‖a‖ / ‖d‖) • d

theorem project_norm (a d : ℂ) : ‖project a d‖ = ‖a‖ := by
  unfold project
  split
  · rfl
  · next ne =>
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)]

theorem project_self (a : ℂ) : project a a = a := by
  unfold project
  split
  · rfl
  · next ne => rw [div_self (norm_ne_zero_iff.mpr ne), one_smul]

def restore (v : ℝ → ℂ) (φ : ℝ → ℝ) (e x : ℝ) := project (v x) (blend v φ e x)

theorem restore_zero (v : ℝ → ℂ) (φ : ℝ → ℝ) : restore v φ 0 = v := by
  funext x
  rw [restore, blend_zero, project_self]

theorem restore_one (v : ℝ → ℂ) (e : ℝ) (h : φ x = 1) : restore v φ e x = v x := by
  simpa [restore, blend, h] using project_self (v x)

theorem project_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {a d : E → ℂ} {t : E}
    (s : ContDiffAt ℝ n (fun u ↦ ‖a u‖) t) (b : ContDiffAt ℝ n d t) (ne : d t ≠ 0) :
    ContDiffAt ℝ n (fun u ↦ project (a u) (d u)) t := by
  apply ((s.div (b.norm ℝ ne) (norm_ne_zero_iff.mpr ne)).smul b).congr_of_eventuallyEq
  filter_upwards [b.continuousAt.eventually_ne ne] with u h
  exact ite_eq_right h

end Submersion.Factorization.ScalarAux
