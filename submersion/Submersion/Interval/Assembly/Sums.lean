module

public import Submersion.Interval.Assembly.Terms
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth Banach-valued parity sums and their low-order estimates

For each fixed derivative order the finitely many initial products have
compact support. A geometric series controls the rest. For the prescribed
low order we obtain a bound independent of all higher norms and radii.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Gaps} {R : Radii} {m : ℕ} {F : ℕ → ℝ → V} {ε : ℝ}

def piece (D : Gaps) (R : Radii) (F : ℕ → ℝ → V) (p k : ℕ) : ℝ → V :=
  if k % 2 = p then term D R k (F k) else fun _ ↦ 0

def bank (D : Gaps) (R : Radii) (F : ℕ → ℝ → V) (p : ℕ) (x : ℝ) :=
  ∑' k, piece D R F p k x

theorem piece_le (D : Gaps) (R : Radii) (F : ℕ → ℝ → V) (j p k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (piece D R F p k) t‖ ≤ ‖iteratedDeriv j (term D R k (F k)) t‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, piece]
  split
  · exact le_rfl
  · simp

private theorem majorant (h : ∀ k, Controlled D (m+k+1) (F k))
    (fit : Fits D R m F ε) (pe : 0 ≤ ε) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ k x, ‖iteratedDeriv j (term D R k (F k)) x‖ ≤ v k := by
  have prefix_bound (k : ℕ) :
      ∃ B : ℝ, ∀ x, ‖iteratedDeriv j (term D R k (F k)) x‖ ≤ B := by
    have c := ((term_smooth (h k) R k).continuous_iteratedFDeriv (m := j) (by simp)).norm
    obtain ⟨B, b⟩ := c.bddAbove_range_of_hasCompactSupport
      (((term_compact D R k (F k)).iteratedFDeriv (𝕜 := ℝ) j).comp_left (g := norm) norm_zero)
    refine ⟨B, fun x ↦ ?_⟩
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact b (mem_range_self x)
  choose B b using prefix_bound
  obtain ⟨A, pa, cut⟩ := uniform_cutoff j
  let tail (k : ℕ) : ℝ := 2^j * A * ε * (1/2)^(m+k-j)
  let v (k : ℕ) := if j < k then tail k else B k
  have sum : Summable tail := by
    rw [← summable_nat_add_iff j]
    have e (n) : m + (n+j) - j = m+n := by omega
    simp only [tail, e, pow_add, ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have eq : tail =ᶠ[atTop] v := by
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [v, hn]
  refine ⟨v, (summable_congr_atTop eq).mp sum, fun k x ↦ ?_⟩
  unfold v
  split
  · exact inner_bound cut pa le_rfl h fit pe (by omega) (by omega) x
  · exact b k x

variable [CompleteSpace V]

theorem bank_series (h : ∀ k, Controlled D (m+k+1) (F k)) (fit : Fits D R m F ε)
    (pe : 0 ≤ ε) (p : ℕ) :
    ContDiff ℝ ∞ (bank D R F p) ∧ ∀ j x,
      ‖iteratedDeriv j (bank D R F p) x‖ =
        ‖∑' k, iteratedFDeriv ℝ j (piece D R F p k) x‖ := by
  choose v sum bound using majorant h fit pe
  have s (k) : ContDiff ℝ ∞ (piece D R F p k) := by
    unfold piece
    split
    · exact term_smooth (h k) R k
    · exact contDiff_const
  have b (j k : ℕ) (x : ℝ) (_ : (j : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ j (piece D R F p k) x‖ ≤ v j k :=
    (piece_le D R F j p k x).trans (bound j k x)
  refine ⟨contDiff_tsum s (fun j _ ↦ sum j) b, ?_⟩
  intro j x
  unfold bank
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_tsum s (fun j _ ↦ sum j) b le_top]

theorem bank_flat (h : ∀ k, Controlled D (m+k+1) (F k)) (fit : Fits D R m F ε)
    (pe : 0 ≤ ε) (p : ℕ) {x : ℝ} (hx : x ∈ D.zeros) : FlatAt (bank D R F p) x := by
  intro j
  have zero (k) : iteratedFDeriv ℝ j (piece D R F p k) x = 0 := by
    apply norm_le_zero_iff.mp
    refine (piece_le D R F j p k x).trans ?_
    have off : x ∉ tsupport ((D.shells R).cutoff k) := fun hmem ↦ D.outside R hmem hx
    rw [(term_zero off).iteratedDeriv_eq]
    simp
  rw [← norm_eq_zero, (bank_series h fit pe p).2 j x]
  simp [zero]

def lowConstant (m : ℕ) (A : ℝ) := 2^m * A * 2^m

theorem bank_bound {A B : ℝ} (cut : CutBound m A) (pa : 0 ≤ A)
    (h : ∀ k, Controlled D (m+k+1) (F k)) (fit : Fits D R m F ε)
    (pe : 0 ≤ ε) (small : ε ≤ B) (outer : ∀ j ≤ m, ∀ t, ‖iteratedDeriv j (F 0) t‖ ≤ B)
    (p : ℕ) (x : ℝ) (j : ℕ) (hj : j ≤ m) :
    ‖iteratedDeriv j (bank D R F p) x‖ ≤ 2 * lowConstant m A * B := by
  have pb := pe.trans small
  have loc : 0 ≤ lowConstant m A := by unfold lowConstant; positivity
  have ge := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (lowConstant m A * B)
  rw [show lowConstant m A * B * (1 - 1/2)⁻¹ = 2 * lowConstant m A * B by ring] at ge
  rw [(bank_series h fit pe p).2 j x]
  apply tsum_of_norm_bounded ge
  intro k
  refine (piece_le D R F j p k x).trans ?_
  have pj : (2:ℝ)^j ≤ 2^m := pow_le_pow_right₀ (by norm_num) hj
  by_cases hk : k = 0
  · subst k
    rw [pow_zero, mul_one]
    by_cases hx : x ∈ tsupport ((D.shells R).cutoff 0)
    · have e := term_bound cut hj (h 0) (by omega : j ≤ m+0+1) le_rfl pb (outer j hj) hx
      rw [Nat.sub_self, pow_zero, mul_one, ← mul_assoc] at e
      exact e.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right pj pa) pj (by positivity) (by positivity)) pb)
    · rw [(term_zero hx).iteratedDeriv_eq]
      simp [mul_nonneg loc pb]
  have u : 2^m * A ≤ lowConstant m A :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  refine (inner_bound cut pa hj h fit pe (Nat.pos_of_ne_zero hk) (by omega) x).trans ?_
  exact mul_le_mul (mul_le_mul u small pe loc)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ m+k-j))
    (by positivity) (by positivity)

end Submersion.Interval.Assembly
