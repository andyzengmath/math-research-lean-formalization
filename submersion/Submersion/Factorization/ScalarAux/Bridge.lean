module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A rational path between two unit complex numbers

Take a square root on the right semicircle. The straight segment from
one to that root avoids zero. Dividing by its conjugate traces the
required path, with displacement linear in the endpoint displacement.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

open scoped ComplexConjugate

def arc : Set ℂ := {y | ‖y‖ = 1 ∧ 0 ≤ y.re}

theorem arc_compact : IsCompact arc := by
  have eq : arc = Metric.sphere (0 : ℂ) 1 ∩ {y | 0 ≤ y.re} := by
    ext
    simp [arc]
  rw [eq]
  exact (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)

theorem arc_root {a d : ℂ} (h : ‖a‖ = ‖d‖) (ne : d ≠ 0) :
    ∃ y ∈ arc, a = y^2 * d := by
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (a / d) (by decide : 0 < 2)
  have val : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
    rw [← norm_pow, e, norm_div, h, div_self (norm_ne_zero_iff.mpr ne), one_pow]
  rcases le_total 0 w.re with pos | neg
  · exact ⟨w, ⟨val, pos⟩, by rw [e, div_mul_cancel₀ _ ne]⟩
  exact ⟨-w, ⟨by rwa [norm_neg], by simpa using neg⟩,
    by rw [neg_sq, e, div_mul_cancel₀ _ ne]⟩

def ramp (s : ℝ) := Real.smoothTransition (2*s-1)

def segment (y : ℂ) (s : ℝ) : ℂ :=
  1 - (ramp s : ℂ) + (ramp s : ℂ) * conj y

def bridge (y : ℂ) (s : ℝ) : ℂ := (ramp s : ℂ) * conj y / segment y s

theorem segment_ne {y : ℂ} (hy : y ∈ arc) (s : ℝ) : segment y s ≠ 0 := by
  have pos : 0 ≤ ramp s := Real.smoothTransition.nonneg _
  rcases (show ramp s ≤ 1 from Real.smoothTransition.le_one _).eq_or_lt with e | lt
  · have h : ‖conj y‖ = 1 := (Complex.norm_conj y).trans hy.1
    simpa [segment, e] using norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  have r : 0 < (segment y s).re := by
    simp only [segment, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr lt) (mul_nonneg pos hy.2)
  exact fun e ↦ by simp [e] at r

theorem bridge_path {y : ℂ} (hy : y ∈ arc) (s : ℝ) :
    ‖1 + bridge y s * (y^2-1)‖ = 1 := by
  have nz := segment_ne hy s
  have e : y * conj y = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy.1, one_pow, Complex.ofReal_one]
  have eq : 1 + bridge y s * (y^2-1) = conj (segment y s) / segment y s := by
    unfold bridge
    field_simp
    simp [segment]
    linear_combination (ramp s : ℂ) * y * e
  rw [eq, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr nz)]

theorem bridge_zero (y : ℂ) {s : ℝ} (h : s ≤ 1/2) : bridge y s = 0 := by
  simp [bridge, ramp, Real.smoothTransition.zero_of_nonpos (by linarith : 2*s-1 ≤ 0)]

theorem bridge_one {y : ℂ} (hy : y ∈ arc) {s : ℝ} (h : 1 ≤ s) : bridge y s = 1 := by
  have w : ramp s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have ne := segment_ne hy s
  apply (div_eq_one_iff_eq ne).mpr
  simp [segment, w]

theorem ramp_smooth : ContDiff ℝ ∞ (fun t : ℂ × ℝ ↦ ramp t.2) :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    (fun t : ℂ × ℝ ↦ 2*t.2-1))

theorem segment_smooth : ContDiff ℝ ∞ (fun t : ℂ × ℝ ↦ segment t.1 t.2) := by
  have c := Complex.ofRealCLM.contDiff.comp ramp_smooth
  exact (contDiff_const.sub c).add (c.mul (Complex.conjCLE.contDiff.comp contDiff_fst))

theorem bridge_smooth {t : ℂ × ℝ} (ne : segment t.1 t.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : ℂ × ℝ ↦ bridge a.1 a.2) t := by
  have p := (Complex.ofRealCLM.contDiff.comp ramp_smooth).mul
    (Complex.conjCLE.contDiff.comp contDiff_fst)
  simp only [bridge, div_eq_mul_inv]
  exact p.contDiffAt.mul ((segment_smooth.contDiffAt (x := t)).inv ne)

end Submersion.Factorization.ScalarAux
