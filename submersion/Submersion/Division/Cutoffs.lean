module

public import Submersion.Division.Smoothing

/-!
# Smooth cutoffs for the distance to an arbitrary set

Scale the distance superlevel indicator into a fixed coordinate system
before smoothing. A single unit-mass kernel then works at every scale.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Submersion.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Cutoffs (C : Set E) where
  f : ℝ → E → ℝ
  smooth : ∀ t > 0, ContDiff ℝ ∞ (f t)
  nonneg : ∀ t > 0, ∀ x, 0 ≤ f t x
  low : ∀ t > 0, ∀ x, infDist x C ≤ t/8 → f t x = 0
  high : ∀ t > 0, ∀ x, t/2 ≤ infDist x C → f t x = 1
  bound : ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ t > 0, ∀ x, ‖iteratedFDeriv ℝ j (f t) x‖ ≤ t⁻¹ ^ j * A

def level (C : Set E) (t : ℝ) : E → ℝ :=
  {y : E | t/4 < infDist (t • y) C}.indicator (fun _ ↦ 1)

theorem level_range (C : Set E) (t : ℝ) (y) : level C t y ∈ Icc (0:ℝ) 1 := by
  unfold level
  rw [indicator]
  split <;> simp

theorem level_bound (C : Set E) (t : ℝ) (y) : ‖level C t y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (level_range C t y).1]
  exact (level_range C t y).2

theorem near_point {x y : E} {t : ℝ} (p : 0 < t) (h : y ∈ ball (t⁻¹ • x) (1/8)) :
    dist (t • y) x < t/8 := by
  have e := mul_lt_mul_of_pos_left (mem_ball.mp h) p
  have eq := dist_smul₀ t y (t⁻¹ • x)
  rw [smul_inv_smul₀ p.ne', Real.norm_of_nonneg p.le] at eq
  rw [eq]
  exact e.trans_eq (by ring)

theorem level_low {C : Set E} {x y : E} {t : ℝ} (p : 0 < t)
    (low : infDist x C ≤ t/8) (h : y ∈ ball (t⁻¹ • x) (1/8)) : level C t y = 0 := by
  apply indicator_of_notMem
  change ¬ t/4 < infDist (t • y) C
  linarith only [low, near_point p h, infDist_le_infDist_add_dist (x := t • y) (y := x) (s := C)]

theorem level_high {C : Set E} {x y : E} {t : ℝ} (p : 0 < t)
    (high : t/2 ≤ infDist x C) (h : y ∈ ball (t⁻¹ • x) (1/8)) : level C t y = 1 := by
  apply indicator_of_mem
  change t/4 < infDist (t • y) C
  have le := infDist_le_infDist_add_dist (x := x) (y := t • y) (s := C)
  rw [dist_comm] at le
  linarith only [high, p, near_point p h, le]

def cutoffs [FiniteDimensional ℝ E] (C : Set E) : Cutoffs C := by
  letI := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have loc (t) : LocallyIntegrable (level C t) Measure.addHaar := by
    apply (locallyIntegrable_const (1:ℝ)).indicator
    exact (isOpen_lt continuous_const
      ((continuous_infDist_pt C).comp (by fun_prop : Continuous fun y : E ↦ t • y))).measurableSet
  have sm (t) := blur_smooth (loc t)
  refine ⟨fun t x ↦ blur (level C t) (t⁻¹ • x),
    fun t _ ↦ (sm t).comp (by fun_prop : ContDiff ℝ ∞ fun x : E ↦ t⁻¹ • x),
    fun t _ x ↦ blur_nonneg (fun y ↦ (level_range C t y).1) _,
    fun _ p _ h ↦ blur_eq (fun _ hy ↦ level_low p h hy),
    fun _ p _ h ↦ blur_eq (fun _ hy ↦ level_high p h hy), ?_⟩
  intro j
  obtain ⟨A, p, est⟩ := blur_bound E j
  refine ⟨A, p, ?_⟩
  intro t pt x
  rw [iteratedFDeriv_comp_const_smul t⁻¹ ((sm t).of_le (by simp))]
  simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr pt.le) j)]
  exact mul_le_mul_of_nonneg_left (est _ (loc t) (level_bound C t) _) (by positivity)

end Submersion.Division
