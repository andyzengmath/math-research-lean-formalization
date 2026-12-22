module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finsupp.SMul

/-!
# Sequence-space examples

The fifth moment produces a kernel on passing to completions in Example 3.2.
The Fourier weights give a lower bound on the operator distance in Example 8.1.
-/

@[expose] public section

noncomputable section

open Filter Topology UniformSpace

namespace HomDescent.Examples

namespace Moment

/-- Coordinate `n` in Lean carries the positive index `n + 1` of the paper. -/
def index (n : ℕ) : ℝ := n + 1

private theorem one_le_index (n : ℕ) : 1 ≤ index n :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem index_pos (n : ℕ) : 0 < index n := zero_lt_one.trans_le (one_le_index n)

private theorem index_mono : Monotone index :=
  fun _ _ h ↦ add_le_add_left (Nat.cast_le.mpr h) _

private theorem norm_index (n : ℕ) : ‖(index n : ℂ)‖ = index n := by
  rw [Complex.norm_real, Real.norm_of_nonneg (index_pos n).le]

private theorem index_inv_tendsto : Tendsto (fun n ↦ 1 / index n) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Rapid sequences have summable absolute values with every polynomial weight. -/
def rapid : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | ∀ k : ℕ, Summable fun n ↦ index n ^ k * ‖x n‖}
  zero_mem' := by intro k; simp
  add_mem' := by
    intro x y hx hy k
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg (index_pos n).le _) (norm_nonneg _))
      (fun n ↦ ?_) ((hx k).add (hy k))
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (index_pos n).le _)
  smul_mem' := by
    intro c x hx k
    refine ((hx k).mul_left ‖c‖).congr fun n ↦ ?_
    rw [Pi.smul_apply, norm_smul, mul_left_comm]

private theorem summable_weight (k : ℕ) (x : rapid) :
    Summable fun n ↦ index n ^ k * ‖x.val n‖ := x.property k

/-- The paper's `w r` is `weight (2 * r)`. -/
def weight (k : ℕ) (x : rapid) : ℝ := ∑' n, index n ^ k * ‖x.val n‖

private theorem weight_nonneg (k : ℕ) (x : rapid) : 0 ≤ weight k x :=
  tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg (index_pos n).le _) (norm_nonneg _)

private theorem weight_mono {k l : ℕ} (h : k ≤ l) (x : rapid) : weight k x ≤ weight l x :=
  (summable_weight k x).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_index n) h) (norm_nonneg _))
    (summable_weight l x)

private theorem weight_add (k : ℕ) (x y : rapid) :
    weight k (x + y) ≤ weight k x + weight k y := by
  unfold weight
  rw [← (summable_weight k x).tsum_add (summable_weight k y)]
  refine (summable_weight k (x + y)).tsum_le_tsum (fun n ↦ ?_)
    ((summable_weight k x).add (summable_weight k y))
  change index n ^ k * ‖x.val n + y.val n‖ ≤ _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (index_pos n).le _)

private theorem weight_smul (k : ℕ) (c : ℂ) (x : rapid) :
    weight k (c • x) = ‖c‖ * weight k x := by
  unfold weight
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  change index n ^ k * ‖c • x.val n‖ = _
  rw [norm_smul, mul_left_comm]

private theorem summable_moment (x : rapid) :
    Summable fun n ↦ ‖(index n : ℂ) ^ 5 * x.val n‖ := by
  simp only [norm_mul, norm_pow, norm_index]
  exact summable_weight 5 x

/-- The fifth moment, with absolute convergence supplied by rapid decay. -/
def moment : rapid →ₗ[ℂ] ℂ where
  toFun x := ∑' n, (index n : ℂ) ^ 5 * x.val n
  map_add' x y := by
    rw [← (summable_moment x).of_norm.tsum_add (summable_moment y).of_norm]
    exact tsum_congr fun _ ↦ mul_add _ _ _
  map_smul' c x := by
    change _ = c * ∑' n, (index n : ℂ) ^ 5 * x.val n
    rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ mul_left_comm _ _ _

theorem norm_moment_le (x : rapid) : ‖moment x‖ ≤ weight 5 x := by
  change ‖∑' n, (index n : ℂ) ^ 5 * x.val n‖ ≤ _
  refine tsum_of_norm_bounded (summable_weight 5 x).hasSum fun n ↦ ?_
  rw [norm_mul, norm_pow, norm_index]

/-- The moment enters the norm starting at level two. -/
def p (r : ℕ) (x : rapid) : ℝ := weight (2 * r) x + if 2 ≤ r then ‖moment x‖ else 0

theorem weight_le_p (r : ℕ) (x : rapid) : weight (2 * r) x ≤ p r x :=
  le_add_of_nonneg_right (by split <;> simp)

theorem p_le (r : ℕ) (x : rapid) : p r x ≤ weight (2 * r) x + weight 6 x := by
  unfold p
  refine add_le_add le_rfl ?_
  split
  · exact (norm_moment_le x).trans (weight_mono (by decide) x)
  · exact weight_nonneg _ _

private theorem p_nonneg (r : ℕ) (x : rapid) : 0 ≤ p r x :=
  (weight_nonneg _ _).trans (weight_le_p r x)

theorem p_mono {r s : ℕ} (h : r ≤ s) (x : rapid) : p r x ≤ p s x := by
  unfold p
  refine add_le_add (weight_mono (Nat.mul_le_mul_left 2 h) x) ?_
  by_cases hr : 2 ≤ r
  · rw [ite_eq_left hr, ite_eq_left (hr.trans h)]
  · rw [ite_eq_right hr]
    split <;> simp

private theorem p_add (r : ℕ) (x y : rapid) : p r (x + y) ≤ p r x + p r y := by
  unfold p
  rw [add_add_add_comm (weight _ x)]
  refine add_le_add (weight_add _ _ _) ?_
  split
  · rw [map_add]
    exact norm_add_le _ _
  · simp

private theorem p_smul (r : ℕ) (c : ℂ) (x : rapid) : p r (c • x) = ‖c‖ * p r x := by
  unfold p
  rw [weight_smul, mul_add]
  split <;> simp [map_smul]

private theorem p_zero_iff (r : ℕ) (x : rapid) : p r x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply Subtype.ext
    funext n
    have h := (summable_weight (2 * r) x).le_tsum n
      (fun i _ ↦ mul_nonneg (pow_nonneg (index_pos i).le _) (norm_nonneg _))
    apply norm_le_zero_iff.mp
    apply (mul_le_mul_iff_right₀ (pow_pos (index_pos n) (2 * r))).mp
    rw [mul_zero]
    exact h.trans ((weight_le_p r x).trans_eq hx)
  · rintro rfl
    simp [p, weight]

/-- The same rapid sequences equipped with the norm of level `r`. -/
def Level (_r : ℕ) := ↥rapid

instance (r : ℕ) : AddCommGroup (Level r) := inferInstanceAs (AddCommGroup ↥rapid)
instance (r : ℕ) : Module ℂ (Level r) := inferInstanceAs (Module ℂ ↥rapid)
instance (r : ℕ) : Norm (Level r) := ⟨p r⟩

theorem levelCore (r : ℕ) : NormedSpace.Core ℂ (Level r) where
  norm_nonneg := p_nonneg r
  norm_smul := p_smul r
  norm_triangle := p_add r
  norm_eq_zero_iff := p_zero_iff r

instance (r : ℕ) : NormedAddCommGroup (Level r) := .ofCore (levelCore r)
instance (r : ℕ) : NormedSpace ℂ (Level r) := .ofCore (levelCore r)

/-- Banach completion for the norm `p r`. -/
abbrev E (r : ℕ) := Completion (Level r)

def embed (r : ℕ) (x : rapid) : E r := ((show Level r from x) : Completion (Level r))

theorem norm_embed (r : ℕ) (x : rapid) : ‖embed r x‖ = p r x :=
  Completion.norm_coe (show Level r from x)

def downBase (r : ℕ) : Level (r + 1) →L[ℂ] Level r :=
  let f : Level (r + 1) →ₗ[ℂ] Level r :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  f.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact p_mono (Nat.le_succ r) x)

/-- The completed identity on rapidly decreasing sequences. -/
def down (r : ℕ) : E (r + 1) →L[ℂ] E r := (downBase r).completion

@[simp] theorem down_embed (r : ℕ) (x : rapid) : down r (embed (r + 1) x) = embed r x :=
  ContinuousLinearMap.completion_apply_coe (downBase r) (show Level (r + 1) from x)

/-- The scaled vector at the positive index `m + 1`. -/
def spike (m : ℕ) : rapid :=
  ⟨Pi.single m (((index m : ℂ) ^ 5)⁻¹), by
    intro k
    apply summable_of_ne_finset_zero (s := {m})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [Pi.single_eq_of_ne hn]⟩

theorem moment_spike (m : ℕ) : moment (spike m) = 1 := by
  change (∑' n, (index n : ℂ) ^ 5 * (spike m).val n) = 1
  rw [tsum_eq_single m]
  · have hm : (index m : ℂ) ≠ 0 :=
      norm_ne_zero_iff.mp ((norm_index m).trans_ne (index_pos m).ne')
    simp only [spike, Pi.single_eq_same]
    exact mul_inv_cancel₀ (pow_ne_zero _ hm)
  · intro n hn
    simp [spike, Pi.single_eq_of_ne hn]

theorem weight_four_spike (m : ℕ) : weight 4 (spike m) = 1 / index m := by
  rw [weight, tsum_eq_single m]
  · simp only [spike, Pi.single_eq_same, norm_inv, norm_pow, norm_index]
    rw [← div_eq_mul_inv, pow_succ (index m) 4, ← div_div,
      div_self (pow_ne_zero _ (index_pos m).ne')]
  · intro n hn
    simp [spike, Pi.single_eq_of_ne hn]

theorem spike_cauchy : CauchySeq (fun m ↦ embed 2 (spike m)) := by
  refine cauchySeq_of_le_tendsto_0' (s := fun m ↦ embed 2 (spike m))
    (fun m ↦ 1 / index m + 1 / index m) ?_ ?_
  · intro m n h
    have hsub : embed 2 (spike m - spike n) = embed 2 (spike m) - embed 2 (spike n) :=
      Completion.coe_sub (show Level 2 from spike m) (show Level 2 from spike n)
    rw [dist_eq_norm, ← hsub, norm_embed]
    rw [p, ite_eq_left le_rfl, map_sub, moment_spike, moment_spike, sub_self, norm_zero, add_zero]
    change weight 4 (spike m - spike n) ≤ _
    rw [sub_eq_add_neg]
    apply (weight_add _ _ _).trans
    rw [← neg_one_smul ℂ (spike n), weight_smul, norm_neg, norm_one, one_mul,
      weight_four_spike, weight_four_spike]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (index_pos m) (index_mono h))
  · simpa only [zero_add] using index_inv_tendsto.add index_inv_tendsto

theorem spike_tendsto_zero : Tendsto (fun m ↦ embed 1 (spike m)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun m ↦ ?_) index_inv_tendsto
  rw [norm_embed, p, ite_eq_right (by decide : ¬2 ≤ 1), add_zero]
  exact (weight_mono (by decide : 2 * 1 ≤ 4) _).trans_eq (weight_four_spike m)

/-- Example 3.2. The completed transition kills a norm-one limit of scaled vectors. -/
theorem kernel_witness : ∃ x : E 2, Tendsto (fun m ↦ embed 2 (spike m)) atTop (𝓝 x) ∧
    ‖x‖ = 1 ∧ down 1 x = 0 := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete spike_cauchy
  refine ⟨x, hx, tendsto_nhds_unique hx.norm ?_, ?_⟩
  · have h (m : ℕ) : ‖embed 2 (spike m)‖ = 1 / index m + 1 := by
      rw [norm_embed, p, ite_eq_left le_rfl, moment_spike, norm_one]
      exact congrArg (· + 1) (weight_four_spike m)
    simp_rw [h]
    simpa only [zero_add] using index_inv_tendsto.add_const 1
  · apply tendsto_nhds_unique ((down 1).continuous.continuousAt.tendsto.comp hx)
    simpa only [Function.comp_def, down_embed] using spike_tendsto_zero

/-- Keep exactly the first `m` positive indices. -/
def cut (m : ℕ) : rapid →ₗ[ℂ] rapid where
  toFun x := ⟨fun n ↦ if n < m then x.val n else 0, by
    intro k
    apply summable_of_ne_finset_zero (s := Finset.range m)
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [ite_eq_right hn, norm_zero, mul_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext n
    change (if n < m then x.val n + y.val n else 0) =
      (if n < m then x.val n else 0) + (if n < m then y.val n else 0)
    split <;> simp
  map_smul' c x := by
    apply Subtype.ext
    funext n
    change (if n < m then c • x.val n else 0) = c • (if n < m then x.val n else 0)
    split <;> simp

private theorem tail_weight {k r : ℕ} (hk : k + 1 ≤ 2 * (r + 1)) (m : ℕ) (x : rapid) :
    weight k (x - cut m x) ≤ 1 / index m * p (r + 1) x := by
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (index_pos m)]
  refine le_trans ?_ (weight_le_p (r + 1) x)
  unfold weight
  rw [← tsum_mul_left]
  refine ((summable_weight k (x - cut m x)).mul_left (index m)).tsum_le_tsum
    (fun n ↦ ?_) (summable_weight _ x)
  change index m * (index n ^ k * ‖x.val n - (if n < m then x.val n else 0)‖) ≤ _
  split
  · rw [sub_self, norm_zero, mul_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (index_pos n).le _) (norm_nonneg _)
  · rename_i hn
    rw [sub_zero, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      _ ≤ index n * index n ^ k :=
        mul_le_mul_of_nonneg_right (index_mono (le_of_not_gt hn)) (pow_nonneg (index_pos n).le _)
      _ = index n ^ (k + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (one_le_index n) hk

/-- At the lower level the moment contributes only when the input exponent is at least six. -/
theorem truncation_bound (r m : ℕ) (x : rapid) :
    p r (x - cut m x) ≤ 2 / index m * p (r + 1) x := by
  rw [show (2 : ℝ) = 1 + 1 from one_add_one_eq_two.symm, add_div, add_mul, p]
  refine add_le_add (tail_weight (by omega : 2 * r + 1 ≤ 2 * (r + 1)) m x) ?_
  split
  · exact (norm_moment_le _).trans (tail_weight (by omega : 5 + 1 ≤ 2 * (r + 1)) m x)
  · exact mul_nonneg (one_div_pos.mpr (index_pos m)).le (p_nonneg _ _)

private theorem cut_weight (k m r : ℕ) (x : rapid) :
    weight k (cut m x) ≤ index m ^ k * p r x := by
  have h := (weight_mono (Nat.zero_le _) x).trans (weight_le_p r x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg (index_pos m).le k))
  unfold weight
  rw [← tsum_mul_left]
  refine (summable_weight k (cut m x)).tsum_le_tsum (fun n ↦ ?_)
    ((summable_weight 0 x).mul_left _)
  change index n ^ k * ‖if n < m then x.val n else 0‖ ≤ _
  rw [pow_zero, one_mul]
  split
  · rename_i hn
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (index_pos n).le (index_mono hn.le) _) (norm_nonneg _)
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (index_pos m).le _) (norm_nonneg _)

def upBase (r m : ℕ) : Level r →L[ℂ] Level (r + 1) :=
  let f : Level r →ₗ[ℂ] Level (r + 1) :=
    { toFun := fun x ↦ cut m x, map_add' := (cut m).map_add, map_smul' := (cut m).map_smul }
  f.mkContinuous (index m ^ (2 * (r + 1)) + index m ^ 6) (fun x ↦ by
    rw [add_mul]
    exact (p_le (r + 1) (cut m x)).trans
      (add_le_add (cut_weight _ m r x) (cut_weight _ m r x)))

/-- Truncation extends to a bounded map gaining one level. -/
def up (r m : ℕ) : E r →L[ℂ] E (r + 1) := (upBase r m).completion

@[simp] theorem up_embed (r m : ℕ) (x : rapid) :
    up r m (embed r x) = embed (r + 1) (cut m x) :=
  ContinuousLinearMap.completion_apply_coe (upBase r m) (show Level r from x)

theorem up_compatible (r m : ℕ) (x : E (r + 1)) :
    down (r + 1) (up (r + 1) m x) = up r m (down r x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((down (r + 1)).continuous.comp (up (r + 1) m).continuous)
      ((up r m).continuous.comp (down r).continuous)
  | ih x =>
    change ↥rapid at x
    change down (r + 1) (up (r + 1) m (embed (r + 1) x)) = up r m (down r (embed (r + 1) x))
    rw [up_embed, down_embed, down_embed, up_embed]

/-- Error from the input level `r + 1` to the output level `r`. -/
def error (r m : ℕ) : E (r + 1) →L[ℂ] E r :=
  (down r).comp ((down (r + 1)).comp (up (r + 1) m)) - down r

theorem error_norm_le (r m : ℕ) : ‖error r m‖ ≤ 2 / index m := by
  refine (error r m).opNorm_le_bound (div_nonneg zero_le_two (index_pos m).le) ?_
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (error r m).continuous.norm (continuous_const.mul continuous_norm)
  | ih x =>
    change ↥rapid at x
    change ‖down r (down (r + 1) (up (r + 1) m (embed (r + 1) x))) -
      down r (embed (r + 1) x)‖ ≤ 2 / index m * ‖embed (r + 1) x‖
    rw [up_embed, down_embed, down_embed, down_embed, norm_embed, norm_sub_rev]
    have h : embed r x - embed r (cut m x) = embed r (x - cut m x) :=
      (Completion.coe_sub (show Level r from x) (show Level r from cut m x)).symm
    rw [h, norm_embed]
    exact truncation_bound r m x

theorem smoothing (r : ℕ) : Tendsto (fun m ↦ ‖error r m‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun m ↦ norm_nonneg _) (error_norm_le r) ?_
  simpa only [← add_div, one_add_one_eq_two, zero_add] using index_inv_tendsto.add index_inv_tendsto

end Moment

namespace Fourier

/-- The extra weight of a single Sobolev derivative. -/
def frequency (n : ℤ) : ℝ := Real.sqrt (1 + (n : ℝ) ^ 2)

private theorem one_le_frequency (n : ℤ) : 1 ≤ frequency n := by
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem frequency_pos (n : ℤ) : 0 < frequency n :=
  zero_lt_one.trans_le (one_le_frequency n)

/-- Finitely supported Fourier coefficients with their level-`j` Sobolev norm. -/
def size (j : ℕ) (x : ℤ →₀ ℂ) : ℝ :=
  Real.sqrt (∑ n ∈ x.support, (frequency n ^ j * ‖x n‖) ^ 2)

private def coordinates (j : ℕ) (s : Finset ℤ) (x : ℤ →₀ ℂ) : PiLp 2 (fun _ : s ↦ ℂ) :=
  WithLp.toLp 2 fun n ↦ (frequency n : ℂ) ^ j * x n

private theorem norm_coordinates (j : ℕ) (s : Finset ℤ) (x : ℤ →₀ ℂ) (h : x.support ⊆ s) :
    ‖coordinates j s x‖ = size j x := by
  rw [PiLp.norm_eq_of_L2, size]
  apply congrArg Real.sqrt
  calc
    _ = ∑ n : s, (frequency n ^ j * ‖x n‖) ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change ‖(frequency n : ℂ) ^ j * x n‖ ^ 2 = _
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (frequency_pos _).le]
    _ = ∑ n ∈ s, (frequency n ^ j * ‖x n‖) ^ 2 :=
      Finset.sum_coe_sort s (fun n ↦ (frequency n ^ j * ‖x n‖) ^ 2)
    _ = _ := (Finset.sum_subset h fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]).symm

private theorem size_add (j : ℕ) (x y : ℤ →₀ ℂ) : size j (x + y) ≤ size j x + size j y := by
  let s := x.support ∪ y.support
  have h : coordinates j s (x + y) = coordinates j s x + coordinates j s y := by
    apply PiLp.ext
    intro n
    exact mul_add _ _ _
  rw [← norm_coordinates j s (x + y) Finsupp.support_add,
    ← norm_coordinates j s x Finset.subset_union_left,
    ← norm_coordinates j s y Finset.subset_union_right, h]
  exact norm_add_le _ _

private theorem size_smul (j : ℕ) (c : ℂ) (x : ℤ →₀ ℂ) :
    size j (c • x) = ‖c‖ * size j x := by
  have h : coordinates j x.support (c • x) = c • coordinates j x.support x := by
    apply PiLp.ext
    intro n
    exact mul_left_comm _ _ _
  rw [← norm_coordinates j x.support (c • x) Finsupp.support_smul,
    ← norm_coordinates j x.support x (by rfl), h, norm_smul]

private theorem coefficient_le_size (j : ℕ) (n : ℤ) (x : ℤ →₀ ℂ) :
    frequency n ^ j * ‖x n‖ ≤ size j x := by
  by_cases hn : n ∈ x.support
  · apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun i ↦ (frequency i ^ j * ‖x i‖) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hn
  · rw [Finsupp.notMem_support_iff.mp hn, norm_zero, mul_zero]
    exact Real.sqrt_nonneg _

private theorem size_zero_iff (j : ℕ) (x : ℤ →₀ ℂ) : size j x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Finsupp.ext
    intro n
    apply norm_le_zero_iff.mp
    apply (mul_le_mul_iff_right₀ (pow_pos (frequency_pos n) j)).mp
    rw [mul_zero]
    exact (coefficient_le_size j n x).trans_eq h
  · rintro rfl
    simp [size]

private theorem size_mono (j : ℕ) (x : ℤ →₀ ℂ) : size j x ≤ size (j + 1) x := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (frequency_pos n).le _) (norm_nonneg _)) ?_ 2
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_frequency n) (Nat.le_succ j)) (norm_nonneg _)

/-- Trigonometric polynomials at the specified level. -/
def Level (_j : ℕ) := ℤ →₀ ℂ

instance (j : ℕ) : AddCommGroup (Level j) := inferInstanceAs (AddCommGroup (ℤ →₀ ℂ))
instance (j : ℕ) : Module ℂ (Level j) := inferInstanceAs (Module ℂ (ℤ →₀ ℂ))
instance (j : ℕ) : Norm (Level j) := ⟨size j⟩

theorem levelCore (j : ℕ) : NormedSpace.Core ℂ (Level j) where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_smul := size_smul j
  norm_triangle := size_add j
  norm_eq_zero_iff := size_zero_iff j

instance (j : ℕ) : NormedAddCommGroup (Level j) := .ofCore (levelCore j)
instance (j : ℕ) : NormedSpace ℂ (Level j) := .ofCore (levelCore j)

/-- The weighted Fourier sequence model of the Sobolev space. -/
abbrev H (j : ℕ) := Completion (Level j)

def embed (j : ℕ) (x : ℤ →₀ ℂ) : H j := ((show Level j from x) : Completion (Level j))

theorem norm_embed (j : ℕ) (x : ℤ →₀ ℂ) : ‖embed j x‖ = size j x :=
  Completion.norm_coe (show Level j from x)

def downBase (j : ℕ) : Level (j + 1) →L[ℂ] Level j :=
  let f : Level (j + 1) →ₗ[ℂ] Level j :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  f.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact size_mono j x)

/-- The inclusion from one level higher. -/
def down (j : ℕ) : H (j + 1) →L[ℂ] H j := (downBase j).completion

@[simp] theorem down_embed (j : ℕ) (x : ℤ →₀ ℂ) : down j (embed (j + 1) x) = embed j x :=
  ContinuousLinearMap.completion_apply_coe (downBase j) (show Level (j + 1) from x)

def readCoefficient (j : ℕ) (n : ℤ) : Level j →L[ℂ] ℂ :=
  let f : Level j →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (show ℤ →₀ ℂ from x) n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  f.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_frequency n))).trans
      (coefficient_le_size j n x)

/-- Fourier coefficient on the completed space. -/
def coeff (j : ℕ) (n : ℤ) : H j →L[ℂ] ℂ := (readCoefficient j n).fromCompletion

@[simp] theorem coeff_embed (j : ℕ) (n : ℤ) (x : ℤ →₀ ℂ) : coeff j n (embed j x) = x n :=
  ContinuousLinearMap.fromCompletion_apply_coe (readCoefficient j n) (show Level j from x)

theorem coeff_le (j : ℕ) (n : ℤ) (x : H j) : frequency n ^ j * ‖coeff j n x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (continuous_const.mul (coeff j n).continuous.norm) continuous_norm
  | ih x =>
    change ℤ →₀ ℂ at x
    change frequency n ^ j * ‖coeff j n (embed j x)‖ ≤ ‖embed j x‖
    rw [coeff_embed, norm_embed]
    exact coefficient_le_size j n x

theorem coeff_down (j : ℕ) (n : ℤ) (x : H (j + 1)) :
    coeff j n (down j x) = coeff (j + 1) n x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((coeff j n).continuous.comp (down j).continuous)
      (coeff (j + 1) n).continuous
  | ih x =>
    change ℤ →₀ ℂ at x
    change coeff j n (down j (embed (j + 1) x)) = coeff (j + 1) n (embed (j + 1) x)
    rw [down_embed, coeff_embed, coeff_embed]

/-- A single Fourier mode before normalization. -/
def mode (j : ℕ) (n : ℤ) : H j := embed j (Finsupp.single n 1)

theorem norm_mode (j : ℕ) (n : ℤ) : ‖mode j n‖ = frequency n ^ j := by
  rw [mode, norm_embed, size, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, norm_one, mul_one, Real.sqrt_sq (pow_nonneg (frequency_pos n).le _)]

private theorem test_mode {j l : ℕ} (T : H j →L[ℂ] H l) (n : ℤ) :
    frequency n ^ l * ‖coeff l n (T (mode j n))‖ ≤ frequency n ^ j * ‖T‖ := by
  refine (coeff_le _ _ _).trans ((T.le_opNorm _).trans_eq ?_)
  rw [norm_mode, mul_comm]

/-- Example 8.1. A bounded lift to the next level forces distance at least one. -/
theorem norm_id_sub_ge_one (j : ℕ) (T : H j →L[ℂ] H (j + 1)) :
    1 ≤ ‖ContinuousLinearMap.id ℂ (H j) - (down j).comp T‖ := by
  let A := ContinuousLinearMap.id ℂ (H j) - (down j).comp T
  have bound (n : ℤ) : frequency n * (1 - ‖A‖) ≤ ‖T‖ := by
    have hn := pow_pos (frequency_pos n) j
    have ha := (mul_le_mul_iff_right₀ hn).mp (test_mode A n)
    have ht := test_mode T n
    rw [pow_succ, mul_assoc] at ht
    have he : coeff j n (A (mode j n)) = 1 - coeff (j + 1) n (T (mode j n)) := by
      change coeff j n (mode j n - down j (T (mode j n))) = _
      rw [map_sub, coeff_down, mode, coeff_embed, Finsupp.single_eq_same]
    rw [he] at ha
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (frequency_pos n).le)
      ((mul_le_mul_iff_right₀ hn).mp ht)
    have h := norm_add_le (coeff (j + 1) n (T (mode j n))) (1 - coeff (j + 1) n (T (mode j n)))
    rw [add_sub_cancel, norm_one] at h
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl ha))
  by_contra h
  have hpos : 0 < 1 - ‖A‖ := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨m, hm⟩ := exists_nat_gt (‖T‖ / (1 - ‖A‖))
  have hfreq : (m : ℝ) ≤ frequency m := by
    apply Real.le_sqrt_of_sq_le
    rw [Int.cast_natCast]
    exact le_add_of_nonneg_left zero_le_one
  exact (not_le_of_gt ((div_lt_iff₀ hpos).mp (hm.trans_le hfreq))) (bound m)

/-- The identity is excluded even from the closure of all maps factoring through the inclusion. -/
theorem id_not_mem_closure (j : ℕ) :
    ContinuousLinearMap.id ℂ (H j) ∉
      closure (Set.range fun T : H j →L[ℂ] H (j + 1) ↦ (down j).comp T) := by
  let I := ContinuousLinearMap.id ℂ (H j)
  have hs : IsClosed {S : H j →L[ℂ] H j | 1 ≤ ‖I - S‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have hin : (Set.range fun T : H j →L[ℂ] H (j + 1) ↦ (down j).comp T) ⊆
      {S : H j →L[ℂ] H j | 1 ≤ ‖I - S‖} := by
    rintro _ ⟨T, rfl⟩
    exact norm_id_sub_ge_one j T
  intro h
  have hle : 1 ≤ ‖I - I‖ := closure_minimal hin hs h
  rw [sub_self, norm_zero] at hle
  exact (not_le_of_gt zero_lt_one) hle

end Fourier

end HomDescent.Examples
