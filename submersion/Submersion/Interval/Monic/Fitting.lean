module

public import Submersion.Interval.Monic.Residual
public import Mathlib.Tactic.Module

/-!
# Polynomial fitting by iterated divided differences

To fit an extra jet, divide the dividend by the linear factor at the
real part of the root. Multiply the previous decomposition by that
factor, replacing its square by the quadratic minus the constant b².
This procedure uses only real operations.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z b a B : ℝ} {m k : ℕ} {f : ℝ → V}

def errorTerm (z b : ℝ) (f q : ℝ → V) (c d : V) (t : ℝ) :=
  f t - quad z b t • q t - (c + (t-z) • d)

def fitCost (m : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => B
  | k+1 => B + fitCost m B k + 2^m * 2 * fitCost m B k

theorem fit_nonneg (m k : ℕ) (p : 0 ≤ B) : 0 ≤ fitCost m B k := by
  induction k with
  | zero => exact p
  | succ k ih => rw [fitCost]; positivity

def linearCost (m : ℕ) (K : ℝ) := K + 2^m * 2 * K

theorem affine_bound (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (m : ℕ)
    {c d : V} (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B) :
    Bound (box (2*a)) m (fun t ↦ c + (t-z) • d) (linearCost m B) :=
  (constant_bound m hc).add ((linear_bound ha hz m).smul (constant_bound m hd))

theorem error_bound (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a)
    {q : ℝ → V} {c d : V} {K : ℝ} (bf : Bound (box (2*a)) m f B)
    (bq : Bound (box (2*a)) m q K) (hc : ‖c‖ ≤ K) (hd : ‖d‖ ≤ K) :
    Bound (box (2*a)) m (errorTerm z b f q c d)
      (B + 2^m * quadCost m * K + linearCost m K) :=
  (bf.sub ((quad_bound ha hz hb m).smul bq)).sub (affine_bound ha hz m hc hd)

private theorem error_shift [CompleteSpace V] (bf : Bound (box (2*a)) k f B)
    (hz : z ∈ box (2*a)) (q : ℝ → V) (c d : V) :
    errorTerm z b f (fun t ↦ d + (t-z) • q t) (f z - b^2 • d) c =ᶠ[𝓝 z]
      fun t ↦ (t-z) • errorTerm z b (divided z f) q c d t := by
  filter_upwards [isOpen_Ioo.eventually_mem hz] with t ht
  have eq := sub_eq_smul bf.on hz ht
  unfold errorTerm quad
  rw [sub_eq_iff_eq_add.mp eq]
  module

/-- The target order m for the fitted polynomial is independent of k,
the number of jets being fitted. -/
theorem fit [CompleteSpace V] (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a)
    (hb : b ∈ Ioo (0:ℝ) a) (m : ℕ) (bf : Bound (box (2*a)) k f B) :
    ∃ (q : ℝ → V) (c d : V), Bound (box (2*a)) m q (fitCost m B k) ∧
      ‖c‖ ≤ fitCost m B k ∧ ‖d‖ ≤ fitCost m B k ∧
      ∀ j < k, iteratedDeriv j (errorTerm z b f q c d) z = 0 := by
  have p := bf.jets.1
  have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
  induction k generalizing f with
  | zero =>
    exact ⟨fun _ ↦ 0, 0, 0, Bound.zero p, by simpa [fitCost] using p,
      by simpa [fitCost] using p, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    have bg := bf.divided_bound center
    obtain ⟨q, c, d, bq, hc, hd, vanish⟩ := ih bg
    have K := fit_nonneg m k p
    refine ⟨fun t ↦ d + (t-z) • q t, f z - b^2 • d, c, ?_, ?_, ?_, ?_⟩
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
    · intro j hj
      have reg := (error_bound ha hz hb (bg.lower (Nat.zero_le _))
        (bq.lower (Nat.zero_le _)) hc hd).smooth z center
      rw [(error_shift bf center q c d).iteratedDeriv_eq]
      exact shift_jets reg vanish j hj

end Submersion.Interval.Local
