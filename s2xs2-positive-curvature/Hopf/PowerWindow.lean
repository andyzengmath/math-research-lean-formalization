import Hopf.Estimate

/-!
# The power-law examples in the introduction
-/

noncomputable section
namespace Hopf.Ambient

attribute [local irreducible] sec

/-- One interval and error constant for both signs and all positive integer
powers greater than four. -/
theorem power_window (h : CurvatureConclusion) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ t r : ℝ, ∀ n : ℕ, 5 ≤ n →
      0 < t → t < δ → |r| = t^n →
      Admissible t r ∧ (∀ y, 0 < sec t r y) ∧
      ∃ x, (∀ y, sec t r x ≤ sec t r y) ∧
        |sec t r x - (8/9)*t^(2*n+3)| ≤ k*t^(2*n+4) := by
  obtain ⟨ε,c,k,he,hc,hk,bound⟩ := h
  refine ⟨min ε (min c 1),k,lt_min he (lt_min hc zero_lt_one),hk,?_⟩
  intro t r n hn ht hd hr
  obtain ⟨htε,h₁⟩ := lt_min_iff.mp hd
  obtain ⟨htc,ht₁⟩ := lt_min_iff.mp h₁
  have small : |r| ≤ c*t^4 := by
    calc
      |r| = t^n := hr
      _ ≤ t^5 := pow_le_pow_of_le_one ht.le ht₁.le hn
      _ = t*t^4 := by ring
      _ ≤ c*t^4 := mul_le_mul_of_nonneg_right htc.le (by positivity)
  obtain ⟨ha,hp,x,hx,hb⟩ := bound t r ht htε (by rw [hr]; positivity) small
  have sqr : r^2 = t^(2*n) := by rw [← sq_abs, hr, Nat.mul_comm, pow_mul]
  rw [sqr, mul_assoc, mul_assoc, ← pow_add, ← pow_add] at hb
  exact ⟨ha,hp,x,hx,hb⟩

end Hopf.Ambient
