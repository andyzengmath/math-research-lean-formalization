module

public import Submersion.Factorization.Shells
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Passing from shell estimates to one smooth decomposition

The inputs are smooth local factors on the closed supports of the cutoffs,
with the estimates of §2 of the factorization paper. No compatibility is
imposed across different derivative orders. Geometric summability gives a
direct smooth-series proof at the entire flat zero set.
-/

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Submersion.Factorization

/-- Quantitative input *before* forming the products or taking any infinite sums.
The outer term is unrestricted in size. -/
structure LocalFactors (f : ℝ → ℝ) (p : ℕ) extends Shells where
  h : ℕ → Fin p → ℝ → ℝ
  A : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ A j
  away : ∀ x, f x ≠ 0 → 0 < distance x
  local_eq : ∀ m x, toShells.cutoff m x ≠ 0 → (∑ i, h m i x ^ 2) = f x
  cut_smooth : ∀ m x, x ∈ tsupport (toShells.cutoff m) →
    ContDiffAt ℝ ∞ (toShells.cutoff m) x
  h_smooth : ∀ m i x, x ∈ tsupport (toShells.cutoff m) → ContDiffAt ℝ ∞ (h m i) x
  size : ∀ m > 0, ∀ x ∈ tsupport (toShells.cutoff m), distance x ∈ Icc 0 (1 / 2)
  cut_bound : ∀ m > 0, ∀ x ∈ tsupport (toShells.cutoff m), ∀ j ≤ m,
    ‖iteratedDeriv j (toShells.cutoff m) x‖ * distance x ^ j ≤ A j
  h_bound : ∀ m > 0, ∀ i x, x ∈ tsupport (toShells.cutoff m) → ∀ j ≤ m,
    ‖iteratedDeriv j (h m i) x‖ ≤ distance x ^ (m - j)

namespace LocalFactors

variable {p : ℕ} {f : ℝ → ℝ} (D : LocalFactors f p)

def term (m : ℕ) (i : Fin p) (x : ℝ) : ℝ := D.cutoff m x * D.h m i x

theorem term_off {m : ℕ} {x : ℝ} (i : Fin p) (hx : x ∉ tsupport (D.cutoff m)) :
    D.term m i =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht
  exact mul_eq_zero_of_left ht _

theorem term_smooth (m : ℕ) (i : Fin p) : ContDiff ℝ ∞ (D.term m i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (D.cutoff m)
  · exact (D.cut_smooth m x hx).mul (D.h_smooth m i x hx)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (D.term_off i hx)

def bound (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * D.A j

theorem bound_nonneg (k : ℕ) : 0 ≤ D.bound k :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (D.nonneg j)

/-- The distance loss from differentiating the cutoff cancels against the powers
from the derivatives of the local factor. -/
theorem term_bound {k m : ℕ} (hm : 0 < m) (hk : k ≤ m) (i : Fin p) (x : ℝ) :
    ‖iteratedDeriv k (D.term m i) x‖ ≤ D.bound k * (1 / 2) ^ (m - k) := by
  by_cases hx : x ∈ tsupport (D.cutoff m)
  · have hd := D.size m hm x hx
    unfold term bound
    rw [iteratedDeriv_fun_mul ((D.cut_smooth m x hx).of_le (by simp))
        ((D.h_smooth m i x hx).of_le (by simp)), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj' := Finset.mem_range_succ_iff.mp hj
    have h1 := D.cut_bound m hm x hx j (hj'.trans hk)
    have h2 := D.h_bound m hm i x hx (k - j) (by omega)
    rw [show m - (k - j) = j + (m - k) by omega, pow_add] at h2
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [← mul_assoc, mul_assoc _ _ (D.distance x ^ j)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
      (pow_le_pow_left₀ hd.1 hd.2 _) (pow_nonneg hd.1 _)
      (mul_nonneg (Nat.cast_nonneg _) (D.nonneg j))
  · rw [(D.term_off i hx).iteratedDeriv_eq k]
    have hz : iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by simp
    rw [show iteratedDeriv k (0 : ℝ → ℝ) x = 0 from hz, norm_zero]
    exact mul_nonneg (D.bound_nonneg k) (by positivity)

theorem group_smooth (parity : ℕ) (i : Fin p) :
    ContDiff ℝ ∞ (Shells.group D.term parity i) := by
  let u (m : ℕ) (x : ℝ) := if m % 2 = parity then D.term m i x else 0
  let b (k m : ℕ) := D.bound k * (1 / 2) ^ (m - k)
  have hu (m : ℕ) : ContDiff ℝ ∞ (u m) := by
    by_cases h : m % 2 = parity
    · simpa [u, h] using D.term_smooth m i
    · simp only [u, h, ite_false]
      exact contDiff_const
  have hb (k : ℕ) : Summable (b k) := by
    rw [← summable_nat_add_iff k]
    simpa [b] using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (D.bound k)
  refine contDiff_tsum_of_eventually hu (v := b) (fun k _ ↦ hb k) ?_
  intro k _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k] with m hm
  intro x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases h : m % 2 = parity
  · simpa [u, h, b] using D.term_bound (by omega : 0 < m) hm.le i x
  · simp only [h, ite_false, iteratedDeriv_const, ite_self, norm_zero]
    exact mul_nonneg (D.bound_nonneg k) (by positivity)

include D in
/-- One smooth family with exactly twice the original number of components. -/
theorem assemble : SquaresOn univ f (p + p) := by
  let g : Fin p ⊕ Fin p → ℝ → ℝ :=
    Sum.elim (Shells.group D.term 0) (Shells.group D.term 1)
  have hg (j) : ContDiff ℝ ∞ (g j) := by
    cases j with
    | inl i => exact D.group_smooth 0 i
    | inr i => exact D.group_smooth 1 i
  have eq (x : ℝ) : (∑ j, g j x ^ 2) = f x := by
    rw [Fintype.sum_sum_type]
    apply D.toShells.energy D.term x (f x) (D.away x)
    intro k
    by_cases h : D.cutoff k x = 0
    · simp [term, h]
    · simp only [term, mul_pow, ← Finset.mul_sum, D.local_eq k x h]
  let e : (Fin p ⊕ Fin p) ≃ Fin (p + p) := Fintype.equivFinOfCardEq (by simp)
  exact squares_of_identity isOpen_univ (fun i ↦ g (e.symm i))
    (fun i ↦ (hg _).contDiffOn) (fun x _ ↦ (eq x).symm.trans
      (e.symm.sum_comp (fun j ↦ g j x ^ 2)).symm)

end LocalFactors

/-- The transfer from compact scalar data to the exact four-square target. -/
theorem four_of_local_factors {I : Set ℝ} (hI : IsOpen I) {f g p w : ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ p I) (hw : ContDiffOn ℝ ∞ w I)
    (hn : ∀ x ∈ I, w x ≠ 0) (eq : ∀ x ∈ I, g (p x) = w x ^ 2 * f x)
    (D : LocalFactors g 2) : SquaresOn I f 4 :=
  undamp hI hp hw hn eq D.assemble

end Submersion.Factorization
