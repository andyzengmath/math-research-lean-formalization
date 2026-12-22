module

public import Submersion.Factorization.Lift.Zero

/-!
# Transport of the angular estimate

On an interval with one dominant entry in the derivative, its
increment controls length. From a zero of that entry the corresponding
angular estimate then holds everywhere on the interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ x d : ℝ} {F : Fin p → Fin q → ℝ → ℝ} {s : Set ℝ}
  {i : Fin p} {j : Fin q}

theorem count_one [NeZero p] [NeZero q] : 1 ≤ count p q :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr NeZero.one_le)
    (Nat.one_le_cast.mpr NeZero.one_le)

theorem mag_upper [NeZero p] [NeZero q] {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |F i j x| ≤ b) :
    mag F x ≤ count p q * b := by
  apply (sq_le_sq₀ (mag_nonneg F x) (mul_nonneg count_pos.le hb)).mp
  rw [mul_pow]
  exact (mag_le h).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ count_one (by decide))
    (sq_nonneg _))

theorem increment {f : ℝ → ℝ} {b : ℝ} (ord : s.OrdConnected)
    (df : ∀ x ∈ s, DifferentiableAt ℝ f x) (bound : ∀ x ∈ s, |deriv f x| ≤ b)
    {x y} (hx : x ∈ s) (hy : y ∈ s) : |f y - f x| ≤ b * |y - x| := by
  have sub := ord.uIcc_subset hx hy
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le (fun z hz ↦ df z (sub hz))
      (fun z hz ↦ by rw [Real.norm_eq_abs]; exact bound z (sub hz)) left_mem_uIcc right_mem_uIcc

structure Window (F : Fin p → Fin q → ℝ → ℝ) (δ : ℝ) (s : Set ℝ) (d : ℝ)
    (i : Fin p) (j : Fin q) : Prop where
  curve : RankOneCurve δ F
  ord : s.OrdConnected
  sub : s ⊆ Ioo 0 δ
  pos : 0 < d
  acc : ∀ x ∈ s, ∀ a k, |vel (vel F) a k x| ≤ 1
  speed : ∀ x ∈ s, ∀ a k, |vel F a k x| ≤ 2 * d
  lower : ∀ x ∈ s, d ≤ 2 * |vel F i j x|
  sep : ∀ x ∈ s, ∀ y ∈ s, d * |y - x| ≤ 2 * |F i j y - F i j x|

namespace Window

theorem flip (w : Window F δ s d i j) : Window (rev F) δ s d j i where
  curve := rev_curve w.curve
  ord := w.ord
  sub := w.sub
  pos := w.pos
  acc x hx k a := w.acc x hx a k
  speed x hx k a := w.speed x hx a k
  lower := w.lower
  sep := w.sep

theorem close (w : Window F δ s d i j) {t y} (ht : t ∈ s) (hy : y ∈ s)
    (h : F i j t = 0) : d * |t - y| ≤ 2 * mag F y := by
  rw [abs_sub_comm]
  have e := w.sep t ht y hy
  rw [h, sub_zero] at e
  exact e.trans (mul_le_mul_of_nonneg_left (entry_le F y i j) (by norm_num))

theorem bounded (w : Window F δ s d i j) {t y} (ht : t ∈ s) (hy : y ∈ s)
    (h : F i j t = 0) (z) (hz : z ∈ uIcc y t) (a k) : |F a k z| ≤ 5 * mag F y := by
  have inc := increment w.ord (fun r hr ↦ (df w.curve (w.sub hr) a k).differentiableAt)
    (fun r hr ↦ w.speed r hr a k) hy (w.ord.uIcc_subset hy ht hz)
  have dist : |z - y| ≤ |t - y| := by
    rcases mem_uIcc.mp hz with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
      gcongr
      exact h.2
    · rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      linarith
  linarith only [abs_sub_abs_le_abs_sub (F a k z) (F a k y), inc, entry_le F y a k,
    mul_le_mul_of_nonneg_left dist w.pos.le, w.close ht hy h]

theorem change (w : Window F δ s d i j) {t y} (ht : t ∈ s) (hy : y ∈ s)
    (h : F i j t = 0) (a k l) :
    d * |wr F a k l t - wr F a k l y| ≤ 20 * mag F y ^ 2 := by
  have sub := w.ord.uIcc_subset hy ht
  have der (z) (hz : z ∈ uIcc y t) := wr_deriv w.curve (w.sub (sub hz)) a k l
  have b (z) (hz : z ∈ uIcc y t) : |deriv (wr F a k l) z| ≤ 10 * mag F y := by
    rw [(der z hz).deriv]
    have bound := abs_det (w.bounded ht hy h z hz a k) (w.bounded ht hy h z hz a l)
      (w.acc z (sub hz) a k) (w.acc z (sub hz) a l)
    linarith only [bound]
  have inc := increment ordConnected_uIcc (fun z hz ↦ (der z hz).differentiableAt) b
    left_mem_uIcc right_mem_uIcc
  linarith only [mul_le_mul_of_nonneg_left inc w.pos.le,
    mul_le_mul_of_nonneg_left (w.close ht hy h) (mag_nonneg F y)]

theorem propagate [NeZero p] [NeZero q] (w : Window F δ s d i j) {t} (ht : t ∈ s)
    (zero : ∀ k, F i k t = 0) (y) (hy : y ∈ s) : Slow F y := by
  have val := w.bounded ht hy (zero j) t right_mem_uIcc
  have speed := mag_upper (by linarith [w.pos] : 0 ≤ 2 * d) (w.speed y hy)
  intro a k l
  have root := zero_row_bound w.curve (w.sub ht) zero val (w.acc t ht) a j k l
  have start : d * |wr F a k l t| ≤ 50 * mag F y ^ 2 := by
    linarith only [root, mul_le_mul_of_nonneg_right (w.lower t ht) (abs_nonneg (wr F a k l t))]
  have e := abs_sub_abs_le_abs_sub (wr F a k l y) (wr F a k l t)
  rw [abs_sub_comm] at e
  have b : d * |wr F a k l y| ≤ 100 * mag F y ^ 2 := by
    linarith only [start, w.change ht hy (zero j) a k l, mul_le_mul_of_nonneg_left e w.pos.le,
      sq_nonneg (mag F y)]
  linarith only [mul_le_mul_of_nonneg_left b (count_pos (p := p) (q := q)).le,
    mul_le_mul_of_nonneg_right speed (abs_nonneg (wr F a k l y))]

end Window

end Submersion.Factorization.Lift
