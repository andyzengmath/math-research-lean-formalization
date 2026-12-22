module

public import Submersion.Interval.Compact
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# One smooth Hilbert vector for countably many parameter families

Choose positive weights simultaneously for every compact localization and
derivative order. The coordinate decoders absorb the reciprocal weights.
No uniform estimate in the coordinate index is required of the decoders.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Metric
open scoped ContDiff

namespace Submersion.Interval

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Y : Set P}

/-- Compact cutoffs in an arbitrary open set. Each point is in a core
on which one of the cutoffs is identically one. -/
theorem localizers (op : IsOpen Y) :
    ∃ χ : ℕ → P → ℝ, (∀ m, ContDiff ℝ ∞ (χ m)) ∧ (∀ m, HasCompactSupport (χ m)) ∧
      (∀ m x, x ∉ Y → χ m =ᶠ[𝓝 x] 0) ∧ ∀ x ∈ Y, ∃ m, χ m =ᶠ[𝓝 x] 1 := by
  obtain ⟨u, hu, su, ru⟩ := op.exists_contDiff_support_eq (n := ⊤)
  let b (m : ℕ) : ContDiffBump (0 : P) := ⟨m+1, m+2, by positivity, by linarith⟩
  let φ (m : ℕ) (x : P) := (m : ℝ) * u x - 1
  have s (m) : ContDiff ℝ ∞ (φ m) := (contDiff_const.mul su).sub contDiff_const
  refine ⟨fun m x ↦ b m x * Real.smoothTransition (φ m x),
    fun m ↦ (b m).contDiff.mul (Real.smoothTransition.contDiff.comp (s m)),
    fun m ↦ (b m).hasCompactSupport.mul_right, ?_, ?_⟩
  · intro m x hx
    have z : u x = 0 := by simpa [← hu, mem_support] using hx
    have neg : φ m x < 0 := by simp [φ, z]
    filter_upwards [(s m).continuous.continuousAt.eventually (gt_mem_nhds neg)] with y hy
    rw [Real.smoothTransition.zero_of_nonpos hy.le, mul_zero, Pi.zero_apply]
  · intro x hx
    have p : 0 < u x := lt_of_le_of_ne (ru (mem_range_self _)).1
      (Ne.symm (show u x ≠ 0 from (show x ∈ support u by rwa [hu])))
    obtain ⟨m, hm⟩ := exists_nat_gt (max ‖x‖ (2 / u x))
    have big : 1 < φ m x := by
      unfold φ
      linarith [(div_lt_iff₀ p).mp (lt_of_le_of_lt (le_max_right _ _) hm)]
    have core : x ∈ ball 0 (b m).rIn := by
      rw [mem_ball, dist_zero_right]
      change ‖x‖ < (m : ℝ) + 1
      linarith [le_max_left ‖x‖ (2 / u x)]
    refine ⟨m, ?_⟩
    filter_upwards [(s m).continuous.continuousAt.eventually (lt_mem_nhds big),
      isOpen_ball.mem_nhds core] with t ht hb
    rw [(b m).one_of_mem_closedBall (ball_subset_closedBall hb),
      Real.smoothTransition.one_of_one_le ht.le, one_mul, Pi.one_apply]

theorem smooth_series {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (yo : IsOpen Y) {f : ℕ → P → V} (sf : ∀ n, ContDiffOn ℝ ∞ (f n) Y) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      (∀ x ∈ Y, Summable (fun n ↦ r n • f n x)) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ∑' n, r n • f n x) Y := by
  obtain ⟨χ, sc, cc, off, core⟩ := localizers yo
  let g (m n : ℕ) := χ m • f n
  have sg (m n) : ContDiff ℝ ∞ (g m n) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Y
    · exact (sc m).contDiffAt.smul ((sf n).contDiffAt (yo.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      filter_upwards [off m x hx] with t ht
      change χ m t • f n t = 0
      rw [show χ m t = 0 from ht, zero_smul]
  have bound (m n k : ℕ) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k (g m n) x‖ ≤ B := by
    have c : HasCompactSupport (g m n) := (cc m).smul_right
    have s := ((sg m n).continuous_iteratedFDeriv (m := k) (by simp)).norm
    obtain ⟨B, hB⟩ := s.bddAbove_range_of_hasCompactSupport
      ((c.iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := norm) norm_zero)
    exact ⟨B, fun x ↦ hB (mem_range_self x)⟩
  choose B hB using bound
  let D (n k) := ∑ m ∈ Finset.range (n+1), |B m n k|
  obtain ⟨r, p, small⟩ := diagonal_weights D
  have est (m k : ℕ) : ∀ᶠ n in cofinite, ∀ x,
      ‖iteratedFDeriv ℝ k (r n • g m n) x‖ ≤ (1/2 : ℝ)^n := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop k] with n hm hk
    intro x
    rw [iteratedFDeriv_const_smul_apply ((sg m n).contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (p n).le]
    have le : B m n k ≤ D n k := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j ↦ |B j n k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range_succ_iff.mpr hm))
    exact (mul_le_mul_of_nonneg_left ((hB m n k x).trans le) (p n).le).trans (small n k hk)
  have sum := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨r, p, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm⟩ := core x hx
    refine .of_norm_bounded_eventually sum ?_
    filter_upwards [est m 0] with n hn
    simpa [g, hm.eq_of_nhds] using hn x
  · intro x hx
    obtain ⟨m, hm⟩ := core x hx
    have smooth : ContDiff ℝ ∞ (fun t ↦ ∑' n, r n • g m n t) :=
      contDiff_tsum_of_eventually (fun n ↦ (sg m n).const_smul (r n))
        (fun _ _ ↦ sum) (fun k _ ↦ est m k)
    refine (smooth.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hm] with t ht
    simp [g, ht]

/-- The encoded vector and every decoder are fixed over Y. -/
theorem pack {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (yo : IsOpen Y) {u : ∀ n, P → E n} (s : ∀ n, ContDiffOn ℝ ∞ (u n) Y) :
    ∃ (Γ : P → lp E 2) (read : ∀ n, lp E 2 →L[ℝ] E n), ContDiffOn ℝ ∞ Γ Y ∧
      ∀ n y, y ∈ Y → read n (Γ y) = u n y := by
  let j (n) := lp.singleContinuousLinearMap ℝ E 2 n
  let e (n) := lp.evalCLM ℝ E 2 n
  obtain ⟨r, p, sum, smooth⟩ :=
    smooth_series yo (fun n ↦ (j n).contDiff.comp_contDiffOn (s n))
  refine ⟨_, fun n ↦ (r n)⁻¹ • e n, smooth, ?_⟩
  intro n y hy
  change (r n)⁻¹ • e n (∑' i, r i • (j i ∘ u i) y) = u n y
  rw [(e n).map_tsum (sum y hy), tsum_eq_single n]
  · rw [map_smul, inv_smul_smul₀ (p n).ne']
    exact lp.single_apply_self 2 n (u n y)
  · intro i hi
    rw [map_smul]
    change r i • (lp.single 2 i (u i y) : lp E 2) n = 0
    simp [lp.single_apply, Ne.symm hi]

end Submersion.Interval
