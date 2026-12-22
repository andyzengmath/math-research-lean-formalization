module

public import Submersion.Interval.Windows.Deflate

/-!
# A common vanishing power in the two recovered factors

After removal of the first nonzero order k ≥ 2M, give each
factor a power M. Put the remaining k−2M powers on the left.
The size of the residual derivatives is local to the center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Local Factorization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
  {x z K R : ℝ} {j M k : ℕ}

theorem local_jets (j : ℕ) (h : ContDiffAt ℝ ∞ f z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝 z, ∀ i ≤ j, ‖iteratedDeriv i f t‖ ≤ K := by
  let B (i : Fin (j+1)) := ‖iteratedDeriv i.val f z‖ + 1
  have pos (i) : 0 ≤ B i := by unfold B; positivity
  have est : ∀ᶠ t in 𝓝 z, ∀ i : Fin (j+1), ‖iteratedDeriv i.val f t‖ ≤ B i := by
    apply eventually_all.mpr
    intro i
    have c : ContinuousAt (fun t ↦ ‖iteratedDeriv i.val f t‖) z := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        (h.continuousAt_iteratedFDeriv (k := i.val) (by simp)).norm
    exact (c.eventually (gt_mem_nhds (show ‖iteratedDeriv i.val f z‖ < B i by
      unfold B; linarith))).mono fun _ ht ↦ ht.le
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ ↦ pos i), ?_⟩
  filter_upwards [est] with t ht
  intro i hi
  exact (ht ⟨i, by omega⟩).trans (Finset.single_le_sum (f := B)
    (fun l _ ↦ pos l) (Finset.mem_univ _))

theorem power_jet (p : 0 < R) (near : dist x z < R) (M : ℕ) {i} (hi : i ≤ M) :
    ‖iteratedDeriv i (fun t ↦ (t-z)^M) x‖ * R^i ≤ (M+1:ℝ)^M * R^M := by
  simp only [iteratedDeriv_comp_sub_const i (fun t : ℝ ↦ t^M) z, iteratedDeriv_pow,
    norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have a := (Nat.descFactorial_le_pow M i).trans
      ((Nat.pow_le_pow_left (Nat.le_succ M) i).trans (Nat.pow_le_pow_right (by omega) hi))
    exact_mod_cast a
  · have le : ‖x-z‖ ≤ R := by rw [← dist_eq_norm]; exact near.le
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) le _) (pow_nonneg p.le i)
      ).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hi])

theorem power_control (sm : ContDiffAt ℝ ∞ f x) (le : j ≤ M)
    (k : 0 ≤ K) (b : ∀ i ≤ j, ‖iteratedDeriv i f x‖ ≤ K)
    (p : 0 < R) (l : R ≤ 1) (near : dist x z < R) :
    Control j M (2^j * (M+1:ℝ)^M * K) R (fun t ↦ (t-z)^M • f t) x := by
  intro i hi
  have g (a) (ha : a ≤ i) : ‖iteratedDeriv a f x‖ * R^a ≤ K :=
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ p.le l)).trans (b a (ha.trans hi))
  have sf : ContDiffAt ℝ i (fun t : ℝ ↦ (t-z)^M) x := by fun_prop
  have e := weighted_smul p sf (sm.of_le (by simp))
    (fun a ha ↦ power_jet p near M (ha.trans (hi.trans le))) g
  apply (mul_le_mul_iff_of_pos_right (pow_pos p i)).mp
  rw [mul_assoc (_ * _ * K), ← pow_add, Nat.sub_add_cancel (hi.trans le)]
  refine e.trans ?_
  have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pow
    (by positivity : 0 ≤ (M+1:ℝ)^M * R^M)) k).trans_eq (by ring)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {d n : ℕ}
  {X Y : ℝ → Rows H d} {F : ℝ → Pair H d n}

def excess (z : ℝ) (k M : ℕ) (F : ℝ → Pair H d n) (t : ℝ) : Pair H d n :=
  ((t-z)^(k-M*2) • (F t).1, (F t).2)

theorem excess_smooth (s : ContDiffAt ℝ ∞ F x) (z : ℝ) (k M : ℕ) :
    ContDiffAt ℝ ∞ (excess z k M F) x :=
  ((show ContDiffAt ℝ ∞ (fun t ↦ (t-z)^(k-M*2)) x by fun_prop).smul s.fst).prodMk s.snd

theorem power_good (h : Good Y F x) (p : 0 < M) (ge : M*2 ≤ k)
    (eq : X x = (x-z)^k • Y x) :
    Good X (fun t ↦ (t-z)^M • excess z k M F t) x := by
  refine ⟨(show ContDiffAt ℝ ∞ (fun t ↦ (t-z)^M) x by fun_prop).smul
    (excess_smooth h.smooth z k M), ?_, ?_⟩
  · intro v i
    have e : applyPair (excess z k M F x) v i = (x-z)^(k-M*2) * Y x i v := by
      rw [h.rep.product, applyPair, applyPair, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      exact mul_assoc _ _ _
    rw [eq, apply_scaled, e, ← mul_assoc, ← pow_mul, ← pow_add, Nat.add_sub_of_le ge]
    rfl
  · intro l
    obtain ⟨v, e⟩ := h.rep.image l
    by_cases hz : x = z
    · subst x
      exact ⟨0, by simp [zero_pow p.ne']⟩
    have nz := pow_ne_zero k (sub_ne_zero.mpr hz)
    let c := (x-z)^M * (x-z)^(k-M*2)
    refine ⟨((x-z)^k)⁻¹ • c • v, fun i ↦ ?_⟩
    rw [eq]
    change (x-z)^M * ((x-z)^(k-M*2) * (F x).1 i l) =
      (x-z)^k * Y x i (((x-z)^k)⁻¹ • c • v)
    rw [e, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ nz, ← mul_assoc]

end Submersion.Interval.Windows
