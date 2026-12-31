module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# A common divisor of rapidly decreasing sequences

Let `t` be a sequence of numbers in `(0, 1]` which tends to zero. A sequence is rapidly decreasing
with respect to `t` if it is `O(t ^ R)` for every `R`. For countably many such sequences `a j` there
is one positive sequence `ε` which is rapidly decreasing as well, but so slowly that every `a j` is
`O(ε ^ N)` for every `N` (`exists_rapid_divisor`). In particular `a j / ε` is rapidly decreasing.

This is the elementary step both in the division of flat functions and in the factorization of
rapidly decreasing matrices.
-/

@[expose] public section

open Asymptotics Filter Topology

namespace HUnital

/-- For countably many sequences `a j` which are rapidly decreasing with respect to `t` there is a
positive sequence `ε`, also rapidly decreasing, with `a j = O(ε ^ N)` for all `j` and `N`. -/
theorem exists_rapid_divisor {ι : Type*} [Countable ι] {t : ℕ → ℝ} (ht₀ : ∀ n, 0 < t n)
    (ht₁ : ∀ n, t n ≤ 1) (ht : Tendsto t atTop (𝓝 0)) {a : ι → ℕ → ℝ}
    (ha : ∀ j (R : ℕ), a j =O[atTop] fun n ↦ t n ^ R) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n ≤ 1) ∧ (∀ R : ℕ, ε =O[atTop] fun n ↦ t n ^ R) ∧
      ∀ j (N : ℕ), a j =O[atTop] fun n ↦ ε n ^ N := by
  -- enumerate the sequences, with the zero sequence in addition
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ι)
  let b (m : ℕ) : ℕ → ℝ := (e m).elim 0 a
  have hb (m R : ℕ) : b m =O[atTop] fun n ↦ t n ^ R := by
    change ((e m).elim 0 a) =O[atTop] _
    cases e m with
    | none => exact isBigO_zero _ _
    | some j => exact ha j R
  -- eventually the sequences `b 0, …, b m` are bounded by `t ^ (m * m)`
  have h (m : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∀ j ∈ Set.Iic m, ‖b j n‖ ≤ t n ^ (m * m) := by
    refine eventually_atTop.1 ((eventually_all_finite (Set.finite_Iic m)).2 fun j _ ↦ ?_)
    have h₁ : b j =o[atTop] fun n ↦ t n ^ (m * m) := (hb j (m * m + 1)).trans_isLittleO
      ((isLittleO_pow_pow (Nat.lt_succ_self (m * m))).comp_tendsto ht)
    filter_upwards [h₁.def one_pos] with n hn
    rwa [one_mul, Real.norm_of_nonneg (pow_nonneg (ht₀ n).le _)] at hn
  choose n₀ hn₀ using h
  -- the exponent `K n` tends to infinity
  let K (n : ℕ) : ℕ := Nat.findGreatest (fun m ↦ n₀ m ≤ n) n
  have hK (m : ℕ) : ∀ᶠ n in atTop, m ≤ K n ∧ n₀ (K n) ≤ n := by
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (n₀ m)] with n h₁ h₂
    exact ⟨Nat.le_findGreatest h₁ h₂, Nat.findGreatest_spec (P := fun m ↦ n₀ m ≤ n) h₁ h₂⟩
  have hε₁ (n : ℕ) : t n ^ K n ≤ 1 := pow_le_one₀ (ht₀ n).le (ht₁ n)
  refine ⟨fun n ↦ t n ^ K n, fun n ↦ pow_pos (ht₀ n) _, hε₁, fun R ↦ ?_, fun j N ↦ ?_⟩
  · refine .of_bound 1 ?_
    filter_upwards [hK R] with n hn
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg (ht₀ n).le _),
      Real.norm_of_nonneg (pow_nonneg (ht₀ n).le _)]
    exact pow_le_pow_of_le_one (ht₀ n).le (ht₁ n) hn.1
  · obtain ⟨m, hm⟩ := he (some j)
    have hj : a j = b m := by simp only [b, hm, Option.elim_some]
    rw [hj]
    refine .of_bound 1 ?_
    filter_upwards [hK (max m N)] with n hn
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg (pow_nonneg (ht₀ n).le _) _)]
    refine (hn₀ (K n) n hn.2 m ((le_max_left _ _).trans hn.1)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_of_le_one (pow_nonneg (ht₀ n).le _) (hε₁ n) ((le_max_right _ _).trans hn.1)

end HUnital
