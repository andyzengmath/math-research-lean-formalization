module

public import Submersion.Interval.Image
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.FieldSimp

/-!
# Transporting a single image frame to an open subset of the line

Embed the real line in (-1,1). On the image of the chosen domain damp the
operator by a positive scalar so that it extends smoothly by zero. The range
of an operator is unchanged by positive scalar multiplication. Thus the
qualitative fixed-box theorem suffices once, without increasing the width.
-/

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Submersion.Interval

/-- A diagonal choice of positive multipliers for countably many bounds. -/
theorem diagonal_weights (B : ℕ → ℕ → ℝ) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      ∀ n k, k ≤ n → r n * B n k ≤ (1/2 : ℝ) ^ n := by
  let M (n : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (n+1), |B n k|
  have p (n) : 0 < M n := by unfold M; positivity
  refine ⟨fun n ↦ (1/2 : ℝ)^n / M n, fun n ↦ div_pos (by positivity) (p n), ?_⟩
  intro n k hk
  have le : B n k ≤ M n := by
    have h := Finset.single_le_sum (f := fun j ↦ |B n j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range_succ_iff.mpr hk)
    unfold M
    linarith [le_abs_self (B n k)]
  exact (mul_le_mul_of_nonneg_left le (div_nonneg (by positivity) (p n).le)).trans_eq
    (div_mul_cancel₀ _ (p n).ne')

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem compact_series {u : ℕ → E → V} (s : ∀ n, ContDiff ℝ ∞ (u n))
    (c : ∀ n, HasCompactSupport (u n)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ (∀ x, Summable (fun n ↦ r n • u n x)) ∧
      ContDiff ℝ ∞ (fun x ↦ ∑' n, r n • u n x) := by
  have bound (n k : ℕ) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k (u n) x‖ ≤ B := by
    have h := ((s n).continuous_iteratedFDeriv (m := k) (by simp)).norm
    obtain ⟨B, hB⟩ := h.bddAbove_range_of_hasCompactSupport
      (((c n).iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := norm) norm_zero)
    exact ⟨B, fun x ↦ hB (mem_range_self x)⟩
  choose B hb using bound
  obtain ⟨r, p, le⟩ := diagonal_weights B
  have est (n k : ℕ) (hk : k ≤ n) (x) :
      ‖iteratedFDeriv ℝ k (r n • u n) x‖ ≤ (1/2 : ℝ)^n := by
    rw [iteratedFDeriv_const_smul_apply ((s n).contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (p n).le]
    exact (mul_le_mul_of_nonneg_left (hb n k x) (p n).le).trans (le n k hk)
  have sum := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨r, p, fun x ↦ .of_norm_bounded sum (fun n ↦ ?_), ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Pi.smul_apply] using est n 0 zero_le x
  · refine contDiff_tsum_of_eventually (fun n ↦ (s n).const_smul (r n)) (fun _ _ ↦ sum) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.mpr ⟨k, fun n hn ↦ est n k hn⟩

/-- Banach-valued damping for a bounded open set in a finite-dimensional space. -/
theorem compact_damp [FiniteDimensional ℝ E] {U : Set E} (op : IsOpen U)
    (compact : IsCompact (closure U)) {f : E → V} (sf : ContDiffOn ℝ ∞ f U) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ (fun x ↦ w x • f x) ∧
      (∀ x ∈ U, 0 < w x) ∧ ∀ x ∉ U, w x = 0 := by
  obtain ⟨u, hu, su, ru⟩ := op.exists_contDiff_support_eq (n := ⊤)
  let b (n : ℕ) (x : E) := Real.smoothTransition (n * u x - 1)
  have sb (n : ℕ) : ContDiff ℝ ∞ (b n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul su).sub contDiff_const)
  have off (n : ℕ) (x : E) (hx : x ∉ U) : b n =ᶠ[𝓝 x] 0 := by
    have zero : u x = 0 := by simpa [← hu, mem_support] using hx
    have c : Continuous (fun t ↦ n * u t - 1) := by fun_prop
    have h : (n : ℝ) * u x - 1 < 0 := by simp [zero]
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact Real.smoothTransition.zero_of_nonpos ht.le
  let F (n : ℕ) (x : E) := (b n x, b n x • f x)
  have smooth (n) : ContDiff ℝ ∞ (F n) := by
    apply (sb n).prodMk
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (sb n).contDiffAt.smul (sf.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      filter_upwards [off n x hx] with t ht
      rw [show b n t = 0 from ht, zero_smul]
  have comp (n) : HasCompactSupport (F n) := by
    refine HasCompactSupport.of_support_subset_isCompact compact ?_
    intro x hx
    apply subset_closure
    by_contra h
    have z : b n x = 0 := (off n x h).eq_of_nhds
    exact hx (by simp [F, z])
  obtain ⟨r, pos, sum, s⟩ := compact_series smooth comp
  let w (x) := ∑' n, r n * b n x
  have first (x) : HasSum (fun n ↦ r n * b n x) (∑' n, r n • F n x).1 :=
    (sum x).hasSum.map (ContinuousLinearMap.fst ℝ ℝ V) (ContinuousLinearMap.fst ℝ ℝ V).continuous
  have one (x) : (∑' n, r n • F n x).1 = w x := (first x).tsum_eq.symm
  have two (x) : (∑' n, r n • F n x).2 = w x • f x := by
    rw [← one]
    exact ((sum x).hasSum.map (ContinuousLinearMap.snd ℝ ℝ V)
      (ContinuousLinearMap.snd ℝ ℝ V).continuous).unique (by
        change HasSum (fun n ↦ r n • b n x • f x) _
        simpa only [smul_smul] using (first x).smul_const (f x))
  refine ⟨w, (funext one) ▸ s.fst, (funext two) ▸ s.snd, ?_, ?_⟩
  · intro x hx
    have p : 0 < u x := lt_of_le_of_ne (ru (mem_range_self x)).1
      (Ne.symm (show u x ≠ 0 from (show x ∈ support u by rwa [hu])))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / u x)
    exact (first x).summable.tsum_pos
      (fun i ↦ mul_nonneg (pos i).le (Real.smoothTransition.nonneg _)) n
      (mul_pos (pos n) (Real.smoothTransition.pos_of_pos (sub_pos.mpr ((div_lt_iff₀ p).mp hn))))
  · intro x hx
    have z (n) : b n x = 0 := (off n x hx).eq_of_nhds
    simp [w, z]

def intoBox (x : ℝ) := x / (1 + √(1 + x^2))
def fromBox (t : ℝ) := 2 * t / (1 - t^2)

theorem box_properties (x : ℝ) : 0 < 1 - intoBox x ^ 2 ∧ fromBox (intoBox x) = x := by
  have p : 0 < 1 + √(1 + x^2) := by positivity
  have e : 1 - intoBox x ^ 2 = 2 / (1 + √(1 + x^2)) := by
    unfold intoBox
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + x^2 by positivity)]
  rw [fromBox, e]
  exact ⟨by positivity, by unfold intoBox; field_simp⟩

theorem box_smooth : ContDiff ℝ ∞ intoBox := by
  have h : ContDiff ℝ ∞ (fun x : ℝ ↦ 1 + x ^ 2) := by fun_prop
  exact contDiff_id.div (contDiff_const.add (h.sqrt fun _ ↦ by positivity))
    (fun _ ↦ by positivity)

theorem box_mem (x : ℝ) : intoBox x ∈ factorDomain := by
  have := (box_properties x).1
  change -9/8 < intoBox x ∧ intoBox x < 9/8
  constructor <;> nlinarith [sq_nonneg (intoBox x - 1), sq_nonneg (intoBox x + 1)]

theorem compress_curve {I : Set ℝ} (op : IsOpen I) {f : ℝ → V} (s : ContDiffOn ℝ ∞ f I) :
    ∃ (X : ℝ → V) (w : ℝ → ℝ), ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ w ∧
      (∀ x ∈ I, 0 < w x) ∧ ∀ x ∈ I, X (intoBox x) = w x • f x := by
  let U := {t : ℝ | 0 < 1 - t^2 ∧ fromBox t ∈ I}
  have inv (t) (h : 0 < 1 - t^2) : ContDiffAt ℝ ∞ fromBox t :=
    (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.sub (contDiffAt_id.pow 2)) h.ne'
  have u : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨h, ht⟩
    have c : Continuous (fun z : ℝ ↦ 1 - z^2) := by fun_prop
    exact inter_mem (c.continuousAt.eventually (lt_mem_nhds h))
      ((inv t h).continuousAt.preimage_mem_nhds (op.mem_nhds ht))
  have bounded : U ⊆ Icc (-1) 1 := by
    rintro t ⟨h, _⟩
    constructor <;> nlinarith
  have closed := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal bounded isClosed_Icc)
  have sf : ContDiffOn ℝ ∞ (f ∘ fromBox) U :=
    s.comp (fun t ht ↦ (inv t ht.1).contDiffWithinAt) (fun _ ht ↦ ht.2)
  obtain ⟨r, sr, sm, pos, _⟩ := compact_damp u closed sf
  refine ⟨_, _, sm, sr.comp box_smooth, fun x hx ↦ pos _ ⟨(box_properties x).1, ?_⟩, ?_⟩
  · rwa [(box_properties x).2]
  · intro x _
    simp only [Function.comp_apply, (box_properties x).2]

end Submersion.Interval
