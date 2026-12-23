import Hopf.ArticleRange
import Hopf.ArticleFirst

/-!
# A common interval for both theorems and both power paths
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

attribute [local irreducible] gForm familySection minimum

/-- One choice of the three constants in the paper. Shrinking the interval once
to lie below both c and 1 makes every power of exponent at least five admissible. -/
structure Interval (ε c k : ℝ) : Prop where
  time : 0 < ε
  small : ε ≤ c
  unit : ε ≤ 1
  error : 0 < k
  positive : ∀ t r : ℝ, 0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 → Sharp k t r
  first : ∀ t : ℝ, 0 < |t| → |t| < ε → FirstStage t

variable {ε c k t r : ℝ}

theorem common_interval : ∃ ε c k : ℝ, Interval ε c k := by
  obtain ⟨d,c,k,hd,hc,hk,h⟩ := sharp_window
  obtain ⟨b,hb,hf⟩ := first_stage
  refine ⟨min (min d b) (min c 1),c,k,lt_min (lt_min hd hb) (lt_min hc zero_lt_one),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
    hk,?_,?_⟩
  · exact fun t r ht he ↦ h t r ht ((lt_min_iff.mp (lt_min_iff.mp he).1).1)
  · exact fun t ht he ↦ hf t ht ((lt_min_iff.mp (lt_min_iff.mp he).1).2)

/-- The normalized minimum converges to 8/9 uniformly throughout the punctured window. -/
theorem Interval.uniform (h : Interval ε c k) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, 0 < t → t < δ → 0 < |r| → |r| ≤ c*t^4 →
      |minimum t r / (r^2*t^3) - 8/9| < η := by
  refine ⟨min ε (η/k),lt_min h.time (div_pos hη h.error),?_⟩
  intro t r ht he hr hb
  obtain ⟨hd,hs⟩ := lt_min_iff.mp he
  have err := (h.positive t r ht hd hr hb).normalized
  exact err.trans_lt ((lt_div_iff₀' h.error).mp hs)

/-- The same constants work for all exponents at least five and either sign. -/
theorem Interval.power (h : Interval ε c k) {n : ℕ} (hn : 5 ≤ n)
    (ht : 0 < t) (he : t < ε) (hr : |r| = t^n) :
    Sharp k t r ∧ |minimum t r - (8/9)*t^(2*n+3)| ≤ k*t^(2*n+4) := by
  have small : |r| ≤ c*t^4 := by
    calc
      |r| = t^n := hr
      _ ≤ t^5 := pow_le_pow_of_le_one ht.le (he.le.trans h.unit) hn
      _ = t*t^4 := by ring
      _ ≤ c*t^4 := mul_le_mul_of_nonneg_right (he.le.trans h.small) (by positivity)
  have hx := h.positive t r ht he (by rw [hr]; positivity) small
  have sqr : r^2 = t^(2*n) := by rw [← sq_abs, hr, Nat.mul_comm, pow_mul]
  have err := hx.estimate
  rw [sqr,mul_assoc,mul_assoc,← pow_add,← pow_add] at err
  exact ⟨hx,err⟩

theorem Interval.examples (h : Interval ε c k) (ht : 0 < t) (he : t < ε) :
    (∀ s, |s| = t^15 → Sharp k t s ∧ |minimum t s - (8/9)*t^33| ≤ k*t^34) ∧
    (∀ s, |s| = t^5 → Sharp k t s ∧ |minimum t s - (8/9)*t^13| ≤ k*t^14) :=
  ⟨fun _ ↦ h.power (n := 15) (by decide) ht he,fun _ ↦ h.power le_rfl ht he⟩

/-- One single metric works at all base points and for every tangent two-plane. -/
theorem positive_product :
    ∃ (t : ℝ) (G : E → Form), 0 < t ∧ G = gForm t (t^5) ∧ PositiveMetric G ∧
      ∀ P : Plane, 0 < familySection t (t^5) P := by
  obtain ⟨ε,c,k,h⟩ := common_interval
  have ht := half_pos h.time
  have hp := ((h.examples ht (half_lt_self h.time)).2 _ (abs_of_pos (pow_pos ht 5))).1
  exact ⟨ε/2,_,ht,rfl,hp.metric,hp.positive⟩

end Hopf.Ambient.Article
