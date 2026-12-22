module

public import Submersion.Factorization.GramJets.Center
public import Submersion.Interval.Local.Calculus
public import Mathlib.Analysis.Calculus.Taylor

/-!
# The finite Taylor energy on a real window

The last term uses the maximum norm of the ambient derivative on the
closed window. The remaining terms are the individual Taylor coefficients
at the center, with their factorials and powers of the radius.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local Interval.Fractions

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → V}
  {x r t B : ℝ} {d : ℕ}

def SmoothWindow (g : ℝ → V) (x r : ℝ) : Prop :=
  ∀ t ∈ window r, ContDiffAt ℝ ∞ g (x+t)

def maximum (g : ℝ → V) (x r : ℝ) (d : ℕ) :=
  sSup ((fun t ↦ ‖iteratedDeriv d g (x+t)‖) '' window r)

def size (g : ℝ → V) (x r : ℝ) (d : ℕ) :=
  ∑ j ∈ Finset.range d, ‖iteratedDeriv j g x‖ / (j.factorial : ℝ) * r^j

def energy (g : ℝ → V) (x r : ℝ) (d : ℕ) :=
  size g x r d + r^d / (d.factorial : ℝ) * maximum g x r d

def jetSum (g : ℝ → V) (x r : ℝ) (d : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range d, ((j.factorial : ℝ)⁻¹ * (r*t)^j) • iteratedDeriv j g x

theorem SmoothWindow.center (h : SmoothWindow g x r) (hr : 0 < r) : ContDiffAt ℝ ∞ g x := by
  simpa using h 0 ⟨by linarith, hr.le⟩

theorem peak_last (hr : 0 < r) (s : SmoothWindow g x r) (d : ℕ) :
    ∃ t ∈ window r, maximum g x r d = ‖iteratedDeriv d g (x+t)‖ ∧
      ∀ y ∈ window r, ‖iteratedDeriv d g (x+y)‖ ≤ maximum g x r d := by
  let f := fun t ↦ ‖iteratedDeriv d g (x+t)‖
  have c : ContinuousOn f (window r) := fun t ht ↦
    ((jet_smooth (s t ht) d).continuousAt.norm.comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  obtain ⟨t, ht, b⟩ := isCompact_Icc.exists_isMaxOn
    (show (window r).Nonempty from ⟨0, by constructor <;> linarith⟩) c
  have top : IsGreatest (f '' window r) (f t) :=
    ⟨mem_image_of_mem f ht, by rintro _ ⟨y, hy, rfl⟩; exact b hy⟩
  exact ⟨t, ht, top.csSup_eq, fun y hy ↦ (b hy).trans_eq top.csSup_eq.symm⟩

theorem size_nonneg (g : ℝ → V) (x : ℝ) (hr : 0 < r) (d : ℕ) : 0 ≤ size g x r d := by
  unfold size
  positivity

theorem size_le (hr : 0 < r) (s : SmoothWindow g x r) (d : ℕ) :
    size g x r d ≤ energy g x r d := by
  obtain ⟨_, _, e, _⟩ := peak_last hr s d
  rw [energy, e]
  exact le_add_of_nonneg_right (by positivity)

theorem energy_pos (hr : 0 < r) (s : SmoothWindow g x r) (hd : 0 < d) (nz : g x ≠ 0) :
    0 < energy g x r d := by
  apply lt_of_lt_of_le _ (size_le hr s d)
  unfold size
  exact Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨0, Finset.mem_range.mpr hd, by simpa using norm_pos_iff.mpr nz⟩

theorem jetSum_zero (g : ℝ → V) (x r : ℝ) (hd : 0 < d) : jetSum g x r d 0 = g x := by
  unfold jetSum
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp
  intro j _ ne
  simp [zero_pow ne]

theorem jetSum_bound (hr : 0 < r) (s : SmoothWindow g x r)
    (b : ∀ j < d, |t|^j ≤ B) (pb : 0 ≤ B) :
    ‖jetSum g x r d t‖ ≤ energy g x r d * B := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (size_le hr s d) pb)
  rw [size, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [norm_smul, norm_mul, norm_pow, norm_mul, norm_inv, Real.norm_of_nonneg hr.le,
    Real.norm_eq_abs t, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (b j (Finset.mem_range.mp hj)) (by positivity))
  exact le_of_eq (by ring)

end Submersion.Factorization.GramJets
