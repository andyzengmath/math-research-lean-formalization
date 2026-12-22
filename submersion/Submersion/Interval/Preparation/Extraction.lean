module

public import Submersion.Interval.Preparation.Detection

/-!
# Controlled exact division at a nonreal zero of the finite extension

Retain the complex evaluation in the real fitting recursion. Its real
and imaginary parts force both affine remainder coefficients to vanish.
The remaining Taylor error divides with the existing two-order estimate.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a z b B : ℝ} {m k : ℕ} {f : ℝ → ℝ}

theorem fitted (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a)
    (hb : b ∈ Ioo (0:ℝ) a) (m : ℕ) (bf : Bound (box (2*a)) k f B) :
    ∃ q : ℝ → ℝ, ∃ c d : ℝ, Bound (box (2*a)) m q (fitCost m B k) ∧
      ‖c‖ ≤ fitCost m B k ∧ ‖d‖ ≤ fitCost m B k ∧
      normal k f z b = (c : ℂ) + b * I * d ∧
      ∀ j < k, iteratedDeriv j (errorTerm z b f q c d) z = 0 := by
  have p := bf.jets.1
  have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
  induction k generalizing f with
  | zero =>
    exact ⟨fun _ ↦ 0, 0, 0, Bound.zero p, by simpa [fitCost] using p,
      by simpa [fitCost] using p, by simp [normal_zero], fun _ h ↦ by omega⟩
  | succ k ih =>
    have bg := bf.divided_bound center
    obtain ⟨q, c, d, bq, hc, hd, val, vanish⟩ := ih bg
    have K := fit_nonneg m k p
    refine ⟨fun t ↦ d + (t-z) • q t, f z - b^2 • d, c, ?_, ?_, ?_, ?_, ?_⟩
    · apply ((constant_bound m hd).add ((linear_bound ha hz m).smul bq)).weaken
      rw [fitCost]
      linarith
    · have fz : ‖f z‖ ≤ B := by simpa using bf.jets.2 z center 0 (Nat.zero_le _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, fitCost]
      exact (add_le_add fz ((mul_le_of_le_one_left (norm_nonneg _) (imag_sq ha hb)).trans
        hd)).trans (le_add_of_nonneg_right (by positivity))
    · rw [fitCost]
      exact hc.trans ((le_add_of_nonneg_left p).trans (le_add_of_nonneg_right (by positivity)))
    · rw [normal_first, val, smul_eq_mul, ofReal_sub, ofReal_mul, ofReal_pow]
      linear_combination (b:ℂ)^2 * (d:ℂ) * I_sq
    · have shift : errorTerm z b f (fun t ↦ d + (t-z) • q t) (f z - b^2 • d) c =ᶠ[𝓝 z]
          fun t ↦ (t-z) • errorTerm z b (divided z f) q c d t := by
        filter_upwards [isOpen_Ioo.eventually_mem center] with t ht
        simp only [errorTerm, quad, sub_eq_iff_eq_add.mp (sub_eq_smul bf.on center ht),
          smul_eq_mul]
        ring
      have reg := (error_bound ha hz hb (bg.lower (Nat.zero_le _))
        (bq.lower (Nat.zero_le _)) hc hd).smooth z center
      intro j hj
      rw [shift.iteratedDeriv_eq]
      exact shift_jets reg vanish j hj

theorem exact_quadratic (ha : a ∈ Ioo (0:ℝ) (1/4)) (m : ℕ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ box a, ∀ b ∈ Ioo (0:ℝ) a, ∀ f : ℝ → ℝ,
    Bound (box (2*a)) (m+2) f B → normal (m+2) f z b = 0 →
    ∃ q, Bound (box (2*a)) m q K ∧ ∀ t ∈ box (2*a), f t = quad z b t * q t := by
  let J := fitCost (m+2) B (m+2)
  let A := B + 2^(m+2) * quadCost (m+2) * J + linearCost (m+2) J
  let K := J + 2^m * recipCost m * A
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro z hz b hb f bf zero
  obtain ⟨q, c, d, hq, hc, hd, eq, vanish⟩ := fitted ha hz hb (m+2) bf
  rw [zero] at eq
  have c0 : c = 0 := by simpa using (congrArg Complex.re eq).symm
  have b0 := hb.1.ne'
  have d0 : d = 0 := by simpa [b0] using (congrArg Complex.im eq).symm
  subst c d
  let E := errorTerm z b f q 0 0
  have be : Bound (box (2*a)) (m+2) E A := error_bound ha hz hb bf hq hc hd
  let Q (t : ℝ) := q t + reciprocal z b t • E t
  have bq : Bound (box (2*a)) m Q K :=
    (hq.lower (by omega)).add (divide_residual ha hz hb be vanish)
  refine ⟨Q, bq.weaken (le_max_left _ _), ?_⟩
  intro t _
  rw [show Q t = q t + (quad z b t)⁻¹ * E t from rfl, mul_add,
    mul_inv_cancel_left₀ (quad_pos z hb.1 t).ne']
  simp [E, errorTerm, smul_eq_mul]

end Submersion.Interval.Local.Preparation
