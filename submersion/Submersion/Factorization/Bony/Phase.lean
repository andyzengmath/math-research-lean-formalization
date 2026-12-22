module

public import Submersion.Factorization.Bony.Composition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A change of direction on the right half-plane

The angle is a single constant chosen at the center. First rotate
the center direction to the positive real axis, then use a chord
in the right half-plane. Normalization preserves length exactly.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Metric

def unit (θ : ℝ) : ℂ := Complex.exp (θ*Complex.I)

theorem unit_norm (θ : ℝ) : ‖unit θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem unit_zero : unit 0 = 1 := by simp [unit]

theorem cancel_unit (θ : ℝ) : unit (-θ) * unit θ = 1 := by
  simp [unit, ← Complex.exp_add]

theorem axis (z : ℂ) : z * unit (-z.arg) = (‖z‖ : ℂ) := by
  have e : (‖z‖ : ℂ) * unit z.arg = z := Complex.norm_mul_exp_arg_mul_I _
  exact (congrArg (· * unit (-z.arg)) e.symm).trans
    (by rw [mul_assoc, mul_comm (unit z.arg), cancel_unit, mul_one])

abbrev Parameters := ℝ × ℂ × ℝ

def front (q : Parameters) := q.2.1 * unit (-q.2.2)

def chord (q : Parameters) : ℂ := (1-q.1) • front q + (q.1:ℂ)

def turn (q : Parameters) :=
  (‖q.2.1‖/‖chord q‖) • (chord q * unit ((1-q.1)*q.2.2))

theorem front_smooth : ContDiff ℝ ∞ front := by
  unfold front unit
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem chord_smooth : ContDiff ℝ ∞ chord := by
  have := front_smooth
  unfold chord
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem chord_ne {q : Parameters} (p : q.1 ∈ Icc (0:ℝ) 1) (h : 0 < (front q).re) :
    chord q ≠ 0 := by
  obtain ⟨nn, l⟩ := p
  have u : 0 < (1-q.1)*(front q).re + q.1 := by
    rcases eq_or_lt_of_le nn with e | e
    · simpa [← e] using h
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h.le) e
  intro zero
  have v := congrArg Complex.re zero
  simp [chord] at v
  exact u.ne' v

theorem turn_smooth {q : Parameters} (p : q.1 ∈ Icc (0:ℝ) 1) (h : 0 < (front q).re) :
    ContDiffAt ℝ ∞ turn q := by
  have z : q.2.1 ≠ 0 := by
    intro e
    simp [front, e] at h
  have nonzero := chord_ne p h
  have val : ContDiffAt ℝ ∞ (fun y : Parameters ↦ y.2.1) q := by fun_prop
  have s := chord_smooth.contDiffAt (x := q)
  refine ((val.norm ℝ z).div (s.norm ℝ nonzero) (norm_ne_zero_iff.mpr nonzero)).smul
    (s.mul ?_)
  simp only [unit, ← Complex.ofRealCLM_apply]
  fun_prop

theorem turn_norm {q : Parameters} (p : q.1 ∈ Icc (0:ℝ) 1) (h : 0 < (front q).re) :
    ‖turn q‖ = ‖q.2.1‖ := by
  have ne := chord_ne p h
  rw [turn, norm_smul, norm_mul, unit_norm, mul_one,
    Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)]

theorem turn_zero (z : ℂ) (θ : ℝ) : turn (0, z, θ) = z := by
  have e : chord (0, z, θ) = z * unit (-θ) := by simp [chord, front]
  rw [turn, e]
  simp only [sub_zero, one_mul, mul_assoc, cancel_unit, mul_one, norm_mul, unit_norm]
  by_cases h : z = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h), one_smul]

theorem turn_one (z : ℂ) (θ : ℝ) : turn (1, z, θ) = (‖z‖ : ℂ) := by
  simp [turn, chord, unit_zero, Complex.real_smul]

def region (A c : ℝ) : Set Parameters :=
  (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) A ×ˢ Icc (-Real.pi) Real.pi) ∩
    {q | c ≤ (front q).re}

theorem region_compact (A c : ℝ) : IsCompact (region A c) :=
  (isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)).inter_right
    (isClosed_le continuous_const (Complex.continuous_re.comp front_smooth.continuous))

theorem region_smooth {c : ℝ} (p : 0 < c) (A : ℝ) (q) (h : q ∈ region A c) :
    ContDiffAt ℝ ∞ turn q :=
  turn_smooth h.1.1 (p.trans_le h.2)

end Submersion.Factorization.Bony
