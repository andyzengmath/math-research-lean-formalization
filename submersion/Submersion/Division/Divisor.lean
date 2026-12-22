module

public import Submersion.Division.Cutoffs
public import Submersion.Division.Vanishing
public import Submersion.Factorization.Denominator

/-!
# Building a flat function with prescribed lower bounds

A sum of dyadic superlevel cutoffs is smooth through the zero set.
Termwise differentiation at the zero set gives every vanishing jet,
and one term suffices for the lower bound away from the set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Division

open Factorization.Dyadic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

def term (D : Cutoffs C) (k : ℕ → ℕ) (n : ℕ) (x : E) :=
  (scale n ^ k n) • D.f (scale n) x

theorem term_nonneg (D : Cutoffs C) (k : ℕ → ℕ) (n) (x : E) : 0 ≤ term D k n x :=
  mul_nonneg (pow_nonneg (pos n).le _) (D.nonneg _ (pos n) x)

theorem term_smooth (D : Cutoffs C) (k : ℕ → ℕ) (n) : ContDiff ℝ ∞ (term D k n) :=
  (D.smooth _ (pos n)).const_smul _

theorem term_flat (D : Cutoffs C) (k : ℕ → ℕ) (n) : FlatAlong C (term D k n) := by
  intro x hx
  apply flat_of_local
  have low : infDist x C < scale n/8 := by
    rw [infDist_zero_of_mem hx]
    have p := pos n
    positivity
  filter_upwards [(continuous_infDist_pt C).continuousAt.eventually (gt_mem_nhds low)] with y hy
  rw [term, D.low _ (pos n) y (le_of_lt hy), smul_zero]

theorem summable_cost {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (j : ℕ) {A : ℝ} (p : 0 ≤ A) :
    Summable (fun n ↦ scale n ^ k n * ((scale n)⁻¹ ^ j * A)) := by
  have geo : Summable (fun n ↦ scale n * A) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _
  refine .of_norm_bounded_eventually geo ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hk.eventually (eventually_ge_atTop (j+1))] with n hn
  have s := pos n
  have le := pow_le_pow_of_le_one s.le (le_one n) hn
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [pow_succ, inv_pow]
  field_simp

theorem flat_sum (D : Cutoffs C) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ r : E → ℝ, ContDiff ℝ ∞ r ∧ FlatAlong C r ∧ (∀ x, 0 ≤ r x) ∧
      ∀ x n, scale n/2 ≤ infDist x C → scale n ^ k n ≤ r x := by
  choose A p b using D.bound
  let v (j n : ℕ) := scale n ^ k n * ((scale n)⁻¹ ^ j * A j)
  have sum (j : ℕ) (_ : (j:ℕ∞) ≤ ⊤) : Summable (v j) := summable_cost hk j (p j)
  have est (j n : ℕ) (x : E) (_ : (j:ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ j (term D k n) x‖ ≤ v j n := by
    unfold term v
    rw [iteratedFDeriv_const_smul_apply' ((D.smooth _ (pos n)).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (pow_nonneg (pos n).le _)]
    exact mul_le_mul_of_nonneg_left (b j _ (pos n) _) (pow_nonneg (pos n).le _)
  refine ⟨_, contDiff_tsum (term_smooth D k) sum est, ?_,
    fun x ↦ tsum_nonneg fun n ↦ term_nonneg D k n x, ?_⟩
  · intro x hx j
    rw [iteratedFDeriv_tsum_apply (term_smooth D k) sum est le_top]
    simp only [fun n ↦ term_flat D k n x hx j, tsum_zero]
  · intro x n hn
    have summ : Summable fun i ↦ term D k i x := by
      refine .of_norm_bounded (sum 0 le_top) fun i ↦ ?_
      simpa only [norm_iteratedFDeriv_zero] using est 0 i x le_top
    have h := summ.le_tsum n fun j _ ↦ term_nonneg D k j x
    rwa [term, D.high _ (pos n) x hn, smul_eq_mul, mul_one] at h

omit [NormedSpace ℝ E] in
theorem positive {r : E → ℝ} {k : ℕ → ℕ} (closed : IsClosed C) (ne : C.Nonempty)
    (le : ∀ x n, scale n/2 ≤ infDist x C → scale n ^ k n ≤ r x) {x} (hx : x ∉ C) :
    0 < r x := by
  have p := (closed.notMem_iff_infDist_pos ne).mp hx
  obtain ⟨n, h⟩ := (tends.eventually (gt_mem_nhds p)).exists
  exact (pow_pos (pos n) _).trans_le (le x n (by linarith))

end Submersion.Division
