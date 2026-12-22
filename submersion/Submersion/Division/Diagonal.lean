module

public import Submersion.Division.Divisor

/-!
# One choice of weights for all parameter points, jets and powers

At scale n test the first k derivatives on the joint ball of radius k
against the distance to the power k². The largest successful k up to n
tends to infinity. Only the eventual tests are used.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Division

open Factorization.Dyadic

variable {D E P V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Quadratic smallness after division by every power of a fixed function. -/
def Dominates (S : Set D) (r : D → ℝ) (f : D → V) : Prop :=
  ∀ x ∈ S, ∀ j s : ℕ, ∀ᶠ y in 𝓝 x,
    ‖iteratedFDeriv ℝ j f y‖ ≤ ‖r y ^ s‖ * ‖y - x‖ ^ 2

theorem Dominates.next {S : Set D} {r : D → ℝ} {f : D → V}
    (h : Dominates S r f) : Dominates S r (fderiv ℝ f) := by
  intro x hx j s
  simpa only [norm_iteratedFDeriv_fderiv] using h x hx (j+1) s

def Test (C : Set E) (f : E × P → V) (n k : ℕ) : Prop :=
  ∀ j ≤ k, ∀ x : E × P, ‖x‖ ≤ k → infDist x.1 C ≤ scale n →
    ‖iteratedFDeriv ℝ j f x‖ ≤ infDist x.1 C ^ (k^2)

variable {C : Set E} {f : E × P → V}

section Compact

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

theorem test_eventually (hc : IsClosed C) (ne : C.Nonempty)
    (sf : ContDiff ℝ ∞ f) (flat : FlatAlong (over P C) f) (k : ℕ) :
    ∀ᶠ n in atTop, Test C f n k := by
  have one (j : ℕ) : ∀ᶠ n in atTop, ∀ x : E × P, ‖x‖ ≤ k → infDist x.1 C ≤ scale n →
      ‖iteratedFDeriv ℝ j f x‖ ≤ infDist x.1 C ^ (k^2) := by
    obtain ⟨A, p, est⟩ := compact_decay sf flat j (k^2+1) k
    have small : Tendsto (fun n ↦ A * scale n) atTop (𝓝 0) := by
      simpa using tends.const_mul A
    filter_upwards [small.eventually (gt_mem_nhds zero_lt_one)] with n hn
    intro x hx h
    obtain ⟨y, hy, e⟩ := hc.exists_infDist_eq_dist ne x.1
    have eq : dist x (y, x.2) = infDist x.1 C := by
      rw [Prod.dist_eq]
      simp [e]
    have b := est x (y, x.2) hy hx (eq.le.trans (h.trans (le_one n)))
    rw [eq, pow_succ', ← mul_assoc] at b
    have le : A * infDist x.1 C ≤ 1 :=
      (mul_le_mul_of_nonneg_left h p).trans (le_of_lt hn)
    exact b.trans (mul_le_of_le_one_left (pow_nonneg infDist_nonneg _) le)
  have all := (eventually_all_finset (Finset.range (k+1))).mpr fun j _ ↦ one j
  exact all.mono fun _ h j hj ↦ h j (Finset.mem_range_succ_iff.mpr hj)

theorem diagonal (hc : IsClosed C) (ne : C.Nonempty) (sf : ContDiff ℝ ∞ f)
    (flat : FlatAlong (over P C) f) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, 0 < k n → Test C f n (k n) := by
  classical
  let k (n : ℕ) := Nat.findGreatest (Test C f n) n
  refine ⟨k, tendsto_atTop.mpr ?_, ?_⟩
  · intro i
    filter_upwards [eventually_ge_atTop i, test_eventually hc ne sf flat i] with n h test
    exact Nat.le_findGreatest h test
  · intro n hn
    exact (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest (Test C f n) n = k n
      from rfl)).2.1 hn.ne'

end Compact

theorem dominates_of_test {r : E → ℝ} (hc : IsClosed C) (ne : C.Nonempty)
    (flat : FlatAlong (over P C) f) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (tests : ∀ n, 0 < k n → Test C f n (k n))
    (lower : ∀ x n, scale n/2 ≤ infDist x C → scale n ^ k n ≤ r x) :
    Dominates (over P C) (fun x ↦ r x.1) f := by
  intro x hx j s
  change x.1 ∈ C at hx
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hk.eventually (eventually_ge_atTop (R+j+s+3)))
  have d : ContinuousAt (fun y : E × P ↦ infDist y.1 C) x :=
    (continuous_infDist_pt C).continuousAt.comp continuousAt_fst
  have lt : infDist x.1 C < scale m := by rw [infDist_zero_of_mem hx]; exact pos m
  filter_upwards [d.eventually (gt_mem_nhds lt), continuousAt_id.norm.eventually
    (gt_mem_nhds hR)] with y hy h
  by_cases mem : y.1 ∈ C
  · rw [flat y mem, norm_zero]
    positivity
  have p := (hc.notMem_iff_infDist_pos ne).mp mem
  obtain ⟨n, hn, lo, hi⟩ := locate p (le_of_lt hy)
  have big : R+j+s+3 ≤ k n := hm n hn
  have yy : ‖y‖ ≤ k n := (le_of_lt h).trans (by exact_mod_cast (show R ≤ k n by omega))
  have small := tests n (by omega) j (by omega) y yy hi
  have power : k n * s + 2 ≤ k n ^ 2 := by
    nlinarith [show s+1 ≤ k n by omega, show 2 ≤ k n by omega]
  have le := pow_le_pow_of_le_one p.le (hi.trans (le_one n)) power
  have first := (pow_le_pow_left₀ p.le hi (k n)).trans (lower _ n lo.le)
  have second : infDist y.1 C ≤ ‖y - x‖ := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact (infDist_le_dist_of_mem hx).trans (le_max_left _ _)
  rw [pow_add, pow_mul] at le
  rw [norm_pow]
  exact (small.trans le).trans (mul_le_mul
    (pow_le_pow_left₀ (pow_nonneg p.le _) (first.trans (le_abs_self _)) s)
    (pow_le_pow_left₀ p.le second 2) (by positivity) (by positivity))

end Submersion.Division
