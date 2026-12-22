module

public import Submersion.Interval.Preparation.Factor

/-!
# Scalar preparation for sequences with a detected finite jet

The least recurrent order fixes the degree. Each lower coefficient tends
to zero, while a positive lower bound at that order recurs arbitrarily
late. The common interval is chosen before the requested derivative
order, and no common parameterization of the sequence is needed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {g : ℕ → ℝ → ℝ} {D : ℕ} {c : ℝ}

def Recurs (g : ℕ → ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ l in atTop, b ≤ ‖cut 0 k (g l) 0‖

theorem recurrent_order (pc : 0 < c) (bound : ∀ l, Bound (box 1) l (g l) 1)
    (big : ∀ l, ∃ j ≤ D, c ≤ ‖iteratedDeriv j (g l) 0‖) :
    ∃ j ≤ D, Recurs g j := by
  have many : ∃ᶠ l in atTop, ∃ j : Fin (D+1), c ≤ ‖iteratedDeriv j.val (g l) 0‖ := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro l
    obtain ⟨j, hj, h⟩ := big l
    exact ⟨⟨j, by omega⟩, h⟩
  obtain ⟨j, frequent⟩ := frequently_exists.mp many
  have pos : 0 < (j.val.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨j.val, Nat.lt_succ_iff.mp j.isLt, c/j.val.factorial, div_pos pc pos, ?_⟩
  apply (frequent.and_eventually (eventually_ge_atTop j.val)).mono
  rintro l ⟨h, le⟩
  rw [cut_diag (bound l) (center_mem zero_lt_one) le, norm_div, Real.norm_of_nonneg pos.le]
  exact div_le_div_of_nonneg_right h pos.le

theorem lower_small {k : ℕ} (minimal : ∀ j < k, ¬ Recurs g j) {τ : ℝ} (pos : 0 < τ) :
    ∀ᶠ l in atTop, LowerSmall k τ (g l) := by
  have all : ∀ᶠ l in atTop, ∀ j : Fin k, ‖cut 0 j.val (g l) 0‖ ≤ τ := by
    apply eventually_all.mpr
    intro j
    have rare : ¬ ∃ᶠ l in atTop, τ ≤ ‖cut 0 j.val (g l) 0‖ :=
      fun h ↦ minimal j.val j.isLt ⟨τ, pos, h⟩
    exact (not_frequently.mp rare).mono fun _ h ↦ le_of_not_ge h
  exact all.mono fun _ h j hj ↦ h ⟨j, hj⟩

/-- The scalar input to the uniform finite-type argument, unconditionally. -/
theorem scalar_preparation : ScalarPreparation := by
  classical
  intro D c pc g bound big
  obtain ⟨j, hj, freq⟩ := recurrent_order pc bound big
  have someOrder : ∃ k, Recurs g k := ⟨j, freq⟩
  let k := Nat.find someOrder
  have kd : k ≤ D := (Nat.find_min' someOrder freq).trans hj
  have minimal : ∀ i < k, ¬ Recurs g i := fun _ hi ↦ Nat.find_min someOrder hi
  obtain ⟨b, pb, late⟩ := (show Recurs g k from Nat.find_spec someOrder)
  obtain ⟨a, ha, prep⟩ := controlled pb k
  refine ⟨k, kd, a, ha, ?_⟩
  intro s
  obtain ⟨τ, K, pt, pk, solve⟩ := prep s
  refine ⟨K, pk, ?_⟩
  intro N
  have use := late.and_eventually ((lower_small minimal pt).and (eventually_ge_atTop (s+k+2)))
  obtain ⟨l, le, det, low, order⟩ := frequently_atTop.mp use N
  exact ⟨l, le, solve (g l) ((bound l).lower order) low det⟩

theorem finite_type (rational : ∀ d r, r ≤ d → RationalBlocks d (width r + 1)) :
    FiniteTypeStep := finite_type_of_rational scalar_preparation rational

theorem smooth_image_factors (rational : ∀ d r, r ≤ d → RationalBlocks d (width r + 1))
    (family : FiniteOrderStep) (d r : ℕ) (le : r ≤ d) : SmoothImageFactors d r :=
  smooth_image_of_rational scalar_preparation rational family d r le

end Submersion.Interval.Local.Preparation
