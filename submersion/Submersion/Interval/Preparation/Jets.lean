module

public import Mathlib.Tactic.LinearCombination
public import Submersion.Interval.Monic.Division

/-!
# Normalized Taylor coefficients and iterated real division

The same function encodes a normalized jet on the diagonal and a
divided difference away from it. The uniform derivative bound loses
exactly one order at each application.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a z b x B : ℝ} {f g : ℝ → ℝ} {n m j : ℕ}

def cut (z : ℝ) (j : ℕ) (f : ℝ → ℝ) := (divided z)^[j] f

theorem cut_zero (z : ℝ) (f : ℝ → ℝ) : cut z 0 f = f := rfl

theorem cut_succ (z : ℝ) (j : ℕ) (f : ℝ → ℝ) :
    cut z (j+1) f = divided z (cut z j f) := Function.iterate_succ_apply' _ _ _

theorem cut_first (z : ℝ) (j : ℕ) (f : ℝ → ℝ) :
    cut z (j+1) f = cut z j (divided z f) := Function.iterate_succ_apply _ _ _

theorem cut_bound (bf : Bound (box a) n f B) (hz : z ∈ box a) (h : m+j ≤ n) :
    Bound (box a) m (cut z j f) B := by
  induction j generalizing m with
  | zero => exact bf.lower (by omega)
  | succ j ih =>
    rw [cut_succ]
    exact (ih (m := m+1) (by omega)).divided_bound hz

theorem cut_val (bf : Bound (box a) n f B) (hz : z ∈ box a) (hx : x ∈ box a) (h : j ≤ n) :
    ‖cut z j f x‖ ≤ B := by
  have b := cut_bound bf hz (m := 0) (j := j) (by omega)
  simpa using b.jets.2 x hx 0 le_rfl

theorem cut_smooth (sf : ContDiffOn ℝ ∞ f (box a)) (hz : z ∈ box a) (j : ℕ) :
    ContDiffOn ℝ ∞ (cut z j f) (box a) := by
  induction j with
  | zero => exact sf
  | succ j ih =>
    rw [cut_succ]
    exact divided_smooth ih hz

theorem cut_shift (sf : ContDiffOn ℝ ∞ f (box a)) (hz : z ∈ box a)
    (j : ℕ) (x) (hx : x ∈ box a) :
    cut z j f x - cut z j f z = (x-z) * cut z (j+1) f x := by
  rw [cut_succ]
  exact sub_eq_smul (cut_smooth sf hz j) hz hx

theorem cut_diag (bf : Bound (box a) n f B) (hz : z ∈ box a) (h : j ≤ n) :
    cut z j f z = iteratedDeriv j f z / j.factorial := by
  induction j generalizing n f with
  | zero => simp [cut_zero]
  | succ j ih =>
    have b := (bf.lower h).divided_bound hz
    rw [cut_first, ih b le_rfl, divided_at bf hz j h, Nat.factorial_succ]
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv_rev]
    ring

theorem cut_continuous (bf : Bound (box a) n f B) (h : j ≤ n) :
    ContinuousOn (fun z ↦ cut z j f z) (box a) := by
  have s := Factorization.smooth_jet isOpen_Ioo bf.on j
  exact (s.continuousOn.div_const _).congr fun _ hz ↦ cut_diag bf hz h

theorem center_mem (ha : 0 < a) : (0:ℝ) ∈ box a := ⟨neg_lt_zero.mpr ha, ha⟩

theorem cut_lip (bf : Bound (box a) n f B) (ha : 0 < a) (hx : x ∈ box a) (h : j+1 ≤ n) :
    ‖cut 0 j f x - cut 0 j f 0‖ ≤ ‖x‖ * B := by
  rw [cut_shift bf.on (center_mem ha) j x hx, sub_zero, norm_mul]
  exact mul_le_mul_of_nonneg_left (cut_val bf (center_mem ha) hx h) (norm_nonneg _)

/-- Test an asserted divided difference by multiplying back, including at z. -/
theorem cut_unique {v : ℝ → ℝ} (sf : ContDiffOn ℝ ∞ f (box a)) (hz : z ∈ box a)
    (sv : ContinuousOn v (box a)) (eq : ∀ y ∈ box a, f y - f z = (y-z) * v y)
    (x) (hx : x ∈ box a) : divided z f x = v x := by
  have aux (y) (hy : y ∈ box a) (ne : y ≠ z) : divided z f y = v y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    exact (sub_eq_smul sf hz hy).symm.trans (eq y hy)
  by_cases e : x = z
  · subst x
    have mem := isOpen_Ioo.mem_nhds hz
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z)
      (((divided_smooth sf hz).contDiffAt mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((sv.continuousAt mem).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds mem] with y hy my
    exact aux y my hy
  exact aux x hx e

/-- The divided differences of a product with an affine function. -/
theorem cut_affine (sf : ContDiffOn ℝ ∞ f (box a)) (sg : ContDiffOn ℝ ∞ g (box a))
    {c : ℝ} (eq : ∀ x ∈ box a, f x = c + (x-b) * g x) (hz : z ∈ box a) (j : ℕ) :
    ∀ x ∈ box a, cut z (j+1) f x = cut z j g x + (z-b) * cut z (j+1) g x := by
  have sc (n) := (cut_smooth sg hz n).continuousOn
  induction j with
  | zero =>
    rw [cut_succ, cut_zero]
    exact cut_unique sf hz ((sc 0).add (continuousOn_const.mul (sc 1))) fun y hy ↦ by
      rw [eq y hy, eq z hz]
      have h := cut_shift sg hz 0 y hy
      rw [cut_zero] at h
      simp only [cut_zero]
      linear_combination (z-b) * h
  | succ j ih =>
    rw [cut_succ z (j+1) f]
    apply cut_unique (cut_smooth sf hz _) hz
      ((sc (j+1)).add (continuousOn_const.mul (sc (j+2))))
    intro y hy
    rw [ih y hy, ih z hz]
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination cut_shift sg hz j y hy + (z-b) * cut_shift sg hz (j+1) y hy

end Submersion.Interval.Local.Preparation
