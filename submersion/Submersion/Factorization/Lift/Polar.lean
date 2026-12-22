module

public import Mathlib.Algebra.BigOperators.Field
public import Submersion.Factorization.Lift.Orientation

/-!
# Smooth polar form of a punctured rank-one curve

Normalize a nonzero column locally and use the orientation lemma.
Contract against this column to recover the entire second direction.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ : ℝ} {F : Fin p → Fin q → ℝ → ℝ}

def rev (F : Fin p → Fin q → ℝ → ℝ) (j i) := F i j

def vel (F : Fin p → Fin q → ℝ → ℝ) (i j) := deriv (F i j)

def energy (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) := ∑ i, ∑ j, F i j x ^ 2

def mag (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) := √(energy F x)

def count (p q : ℕ) : ℝ := (p : ℝ) * q

theorem count_pos [NeZero p] [NeZero q] : 0 < count p q := by
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  unfold count
  positivity

theorem count_rev (p q : ℕ) : count q p = count p q := mul_comm _ _

theorem rev_curve (c : RankOneCurve δ F) : RankOneCurve δ (rev F) where
  pos := c.pos
  smooth i j := c.smooth j i
  zero i j := c.zero j i
  flat i j := c.flat j i
  nonzero x hx := by
    obtain ⟨i, j, h⟩ := c.nonzero x hx
    exact ⟨j, i, h⟩
  outer x hx := by
    obtain ⟨a, b, e⟩ := c.outer x hx
    exact ⟨b, a, fun j i ↦ (e i j).trans (mul_comm _ _)⟩

theorem energy_rev (F : Fin p → Fin q → ℝ → ℝ) : energy (rev F) = energy F := by
  funext x
  exact Finset.sum_comm

theorem mag_rev (F : Fin p → Fin q → ℝ → ℝ) : mag (rev F) = mag F := by
  funext x
  rw [mag, mag, energy_rev]

theorem energy_nonneg (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) : 0 ≤ energy F x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem mag_nonneg (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) : 0 ≤ mag F x :=
  Real.sqrt_nonneg _

theorem mag_sq (F : Fin p → Fin q → ℝ → ℝ) (x : ℝ) : mag F x ^ 2 = energy F x :=
  Real.sq_sqrt (energy_nonneg F x)

theorem unit_bound {a : Fin p → ℝ} (ha : ∑ i, a i ^ 2 = 1) (i) : |a i| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← ha]
  exact Finset.single_le_sum (f := fun k ↦ a k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem entry_le (F : Fin p → Fin q → ℝ → ℝ) (x i j) : |F i j x| ≤ mag F x := by
  apply abs_le_of_sq_le_sq _ (mag_nonneg _ _)
  rw [mag_sq]
  refine (Finset.single_le_sum (f := fun l ↦ F i l x ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun k ↦ ∑ l, F k l x ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem sum_bound {a : Fin p → Fin q → ℝ} {b : ℝ} (h : ∀ i j, |a i j| ≤ b) :
    |∑ i, ∑ j, a i j| ≤ count p q * b := by
  calc
    _ ≤ ∑ i, ∑ j, |a i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin p, ∑ _j : Fin q, b := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ h i j
    _ = _ := by simp [count, mul_assoc]

theorem mag_le {x b : ℝ} (h : ∀ i j, |F i j x| ≤ b) :
    mag F x ^ 2 ≤ count p q * b ^ 2 := by
  rw [mag_sq, ← abs_of_nonneg (energy_nonneg F x)]
  apply sum_bound
  intro i j
  rw [abs_of_nonneg (sq_nonneg _), sq_le_sq]
  exact (h i j).trans (le_abs_self b)

theorem mag_pos (c : RankOneCurve δ F) {x : ℝ} (hx : x ∈ Ioo 0 δ) : 0 < mag F x := by
  obtain ⟨i, j, h⟩ := c.nonzero x hx
  exact (abs_pos.mpr h).trans_le (entry_le F x i j)

theorem energy_smooth {s : Set ℝ} (h : ∀ i j, ContDiffOn ℝ ∞ (F i j) s) :
    ContDiffOn ℝ ∞ (energy F) s :=
  ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (h i j).pow 2

theorem on_tail (c : RankOneCurve δ F) : Ioo 0 δ ⊆ Ioo (-δ) δ :=
  Ioo_subset_Ioo_left (neg_nonpos.mpr c.pos.le)

theorem mag_smooth (c : RankOneCurve δ F) : ContDiffOn ℝ ∞ (mag F) (Ioo 0 δ) := by
  apply ((energy_smooth c.smooth).mono (on_tail c)).sqrt
  exact fun _ hx ↦ (Real.sqrt_pos.mp (mag_pos c hx)).ne'

theorem minor (c : RankOneCurve δ F) {x : ℝ} (hx : x ∈ Ioo 0 δ) (i k j l) :
    F i j x * F k l x = F i l x * F k j x := by
  obtain ⟨a, b, e⟩ := c.outer x hx
  simp only [e]
  ring

theorem orient (c : RankOneCurve δ F) : ∃ n, Chart F (Ioo 0 δ) n := by
  apply Chart.global isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.mpr c.pos)
  intro x hx
  obtain ⟨i, j, h⟩ := c.nonzero x hx
  have nz := ((c.smooth i j).contDiffAt
    (isOpen_Ioo.mem_nhds (on_tail c hx))).continuousAt.eventually_ne h
  obtain ⟨a, b, ab, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hx) nz)
  let g (y : ℝ) := √(∑ k, F k j y ^ 2)
  have s (k) := (c.smooth k j).mono (sub.trans (inter_subset_left.trans (on_tail c)))
  have pos (y) (hy : y ∈ Ioo a b) : 0 < g y := Real.sqrt_pos.mpr
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub hy).2⟩)
  have sg : ContDiffOn ℝ ∞ g (Ioo a b) :=
    (ContDiffOn.sum fun k _ ↦ (s k).pow 2).sqrt fun _ hy ↦ (Real.sqrt_pos.mp (pos _ hy)).ne'
  refine ⟨Ioo a b, fun k y ↦ F k j y / g y, ab, isOpen_Ioo, ordConnected_Ioo,
    fun _ hy ↦ c.nonzero _ (sub hy).1, fun k ↦ (s k).fun_div sg fun _ hy ↦ (pos _ hy).ne', ?_, ?_⟩
  · intro y hy
    have p := Real.sqrt_pos.mp (pos y hy)
    simp only [div_pow, ← Finset.sum_div, g, Real.sq_sqrt p.le, div_self p.ne']
  · intro y hy k r l
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, minor c (sub hy).1, mul_comm (F k l y)]

/-- The polar data are defined on the original punctured interval. -/
structure Polar (F : Fin p → Fin q → ℝ → ℝ) (δ : ℝ)
    (n : Fin p → ℝ → ℝ) (m : Fin q → ℝ → ℝ) : Prop where
  curve : RankOneCurve δ F
  left : ∀ i, ContDiffOn ℝ ∞ (n i) (Ioo 0 δ)
  right : ∀ j, ContDiffOn ℝ ∞ (m j) (Ioo 0 δ)
  left_unit : ∀ x ∈ Ioo 0 δ, ∑ i, n i x ^ 2 = 1
  right_unit : ∀ x ∈ Ioo 0 δ, ∑ j, m j x ^ 2 = 1
  split : ∀ x ∈ Ioo 0 δ, ∀ i j, F i j x = mag F x * n i x * m j x

theorem Polar.flip {n m} (a : Polar F δ n m) : Polar (rev F) δ m n where
  curve := rev_curve a.curve
  left := a.right
  right := a.left
  left_unit := a.right_unit
  right_unit := a.left_unit
  split x hx j i := by rw [mag_rev, rev, a.split x hx, mul_right_comm]

theorem polar (c : RankOneCurve δ F) : ∃ n m, Polar F δ n m := by
  obtain ⟨n, a⟩ := orient c
  let v (j : Fin q) (x : ℝ) := ∑ i, n i x * F i j x
  have eq (x) (hx : x ∈ Ioo 0 δ) (i j) : F i j x = n i x * v j x := by
    calc
      _ = (∑ k, n k x ^ 2) * F i j x := by rw [a.unit x hx, one_mul]
      _ = _ := by
        unfold v
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sq, mul_assoc, ← a.span x hx i k j, mul_left_comm]
  refine ⟨n, fun j x ↦ v j x / mag F x, c, a.smooth, ?_, a.unit, ?_, ?_⟩
  · intro j
    have sv : ContDiffOn ℝ ∞ (v j) (Ioo 0 δ) := ContDiffOn.sum fun i _ ↦
      (a.smooth i).mul ((c.smooth i j).mono (on_tail c))
    exact sv.fun_div (mag_smooth c) fun _ hx ↦ (mag_pos c hx).ne'
  · intro x hx
    have h : ∑ j, v j x ^ 2 = mag F x ^ 2 := by
      rw [mag_sq, energy]
      simp only [eq x hx, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, a.unit x hx, one_mul]
    simp only [div_pow, ← Finset.sum_div, h, div_self (pow_ne_zero 2 (mag_pos c hx).ne')]
  · intro x hx i j
    rw [eq x hx]
    have hp := mag_pos c hx
    field_simp

end Submersion.Factorization.Lift
