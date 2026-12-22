module

public import Submersion.Factorization.Squares
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Compact reduction for four squares

Embed the real line in the unit interval and multiply the transported function by
the square of a positive weight. The same weights make both the cutoff sum and its
product with the transported function smooth across the boundary of the open set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Submersion.Factorization

private theorem weighted (F : ℕ → ℝ → ℝ × ℝ) (hs : ∀ n, ContDiff ℝ ∞ (F n))
    (hc : ∀ n, HasCompactSupport (F n)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      (∀ x, Summable (fun n ↦ r n • F n x)) ∧
      ContDiff ℝ ∞ (fun x ↦ ∑' n, r n • F n x) := by
  have bound (n j : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ j (F n) x‖ ≤ C := by
    have h := ((hs n).continuous_iteratedFDeriv (m := j) (by simp)).norm
    obtain ⟨C, hC⟩ := h.bddAbove_range_of_hasCompactSupport
      (((hc n).iteratedFDeriv (𝕜 := ℝ) j).comp_left (g := norm) norm_zero)
    exact ⟨C, fun x ↦ hC (mem_range_self _)⟩
  choose C hC using bound
  let M (n : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), |C n j|
  have hm (n) : 0 < M n := by unfold M; positivity
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n / M n
  have hr (n) : 0 < r n := div_pos (by positivity) (hm n)
  have small (n j : ℕ) (hj : j ≤ n) (x : ℝ) :
      ‖iteratedFDeriv ℝ j (r n • F n) x‖ ≤ (1 / 2 : ℝ) ^ n := by
    have le : C n j ≤ M n := by
      have ha := Finset.single_le_sum (f := fun k ↦ |C n k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range_succ_iff.mpr hj)
      unfold M
      linarith [le_abs_self (C n j)]
    rw [iteratedFDeriv_const_smul_apply ((hs n).contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (hr n).le]
    exact (mul_le_mul_of_nonneg_left ((hC n j x).trans le) (hr n).le).trans_eq
      (div_mul_cancel₀ _ (hm n).ne')
  have sum := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨r, hr, fun x ↦ .of_norm_bounded sum (fun n ↦ ?_), ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Pi.smul_apply] using small n 0 zero_le x
  · refine contDiff_tsum_of_eventually (fun n ↦ (hs n).const_smul (r n)) (fun _ _ ↦ sum) ?_
    intro j _
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.mpr ⟨j, fun n hn x ↦ small n j hn x⟩

/-- A single positive scalar controls the two global extensions. -/
theorem damp {V : Set ℝ} (hv : IsOpen V) (bounded : V ⊆ Icc (-1) 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ (fun x ↦ w x * f x) ∧
      (∀ x ∈ V, 0 < w x) ∧ ∀ x ∉ V, w x = 0 := by
  obtain ⟨u, hu, su, ru⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  let b (n : ℕ) (x : ℝ) := smoothTransition (n * u x - 1)
  have sb (n : ℕ) : ContDiff ℝ ∞ (b n) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul su).sub contDiff_const)
  have off (n : ℕ) (x : ℝ) (hx : x ∉ V) : b n =ᶠ[𝓝 x] 0 := by
    have zero : u x = 0 := by simpa [← hu, mem_support] using hx
    have c : Continuous (fun t ↦ n * u t - 1) := by fun_prop
    have h : (n : ℝ) * u x - 1 < 0 := by simp [zero]
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact smoothTransition.zero_of_nonpos ht.le
  let F (n : ℕ) (x : ℝ) := (b n x, b n x * f x)
  have sf (n) : ContDiff ℝ ∞ (F n) := by
    apply (sb n).prodMk
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ V
    · exact (sb n).contDiffAt.mul (hf.contDiffAt (hv.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [off n x hx] with t ht
      exact mul_eq_zero_of_left ht _
  have cf (n) : HasCompactSupport (F n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    intro x hx
    by_contra h
    have z : b n x = 0 := (off n _ (mt (@bounded x) h)).eq_of_nhds
    exact hx (by simp [F, z])
  obtain ⟨r, hr, sum, st⟩ := weighted F sf cf
  let w (x : ℝ) := ∑' n, r n * b n x
  have first (x : ℝ) : (∑' n, r n • F n x).1 = w x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).map_tsum (sum x)
  have second (x : ℝ) : (∑' n, r n • F n x).2 = w x * f x := by
    rw [show (∑' n, r n • F n x).2 = ∑' n, r n * (b n x * f x) from
      (ContinuousLinearMap.snd ℝ ℝ ℝ).map_tsum (sum x)]
    simp only [w, ← mul_assoc, tsum_mul_right]
  refine ⟨w, (funext first) ▸ st.fst, (funext second) ▸ st.snd, ?_, ?_⟩
  · intro x hx
    have pos : 0 < u x := lt_of_le_of_ne (ru (mem_range_self x)).1
      (Ne.symm (show u x ≠ 0 from (show x ∈ support u by rwa [hu])))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / u x)
    have summable : Summable (fun n ↦ r n * b n x) :=
      (sum x).map (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous
    exact summable.tsum_pos (fun i ↦ mul_nonneg (hr i).le (smoothTransition.nonneg _)) n
      (mul_pos (hr n) (smoothTransition.pos_of_pos (sub_pos.mpr ((div_lt_iff₀ pos).mp hn))))
  · intro x hx
    have z (n : ℕ) : b n x = 0 := (off n x hx).eq_of_nhds
    simp [w, z]

/-- A bounded change of parameter with a smooth inverse on its open image. -/
private def compress (x : ℝ) : ℝ := x / √(1 + x ^ 2)
private def expand (t : ℝ) : ℝ := t / √(1 - t ^ 2)

private theorem compress_props (x : ℝ) : 0 < 1 - compress x ^ 2 ∧ expand (compress x) = x := by
  have pos : 0 < 1 + x ^ 2 := by positivity
  have e : 1 - compress x ^ 2 = (1 + x ^ 2)⁻¹ := by
    rw [compress, div_pow, Real.sq_sqrt pos.le]
    field_simp
    ring
  rw [expand, e, Real.sqrt_inv]
  exact ⟨inv_pos.mpr pos, by unfold compress; field_simp⟩

/-- A four-square theorem for compactly supported smooth functions on the line
suffices on every open subset, even with unbounded components. -/
theorem four_of_compact (compact : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ x, 0 ≤ g x) → SquaresOn univ g 4) {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (pos : ∀ x ∈ I, 0 ≤ f x) : SquaresOn I f 4 := by
  let V := {t : ℝ | 0 < 1 - t ^ 2 ∧ expand t ∈ I}
  have s (t) (ht : 0 < 1 - t ^ 2) : ContDiffAt ℝ ∞ expand t := by
    exact contDiffAt_id.div ((contDiffAt_const.sub
      (contDiffAt_id.pow 2)).sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne'
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht, hi⟩
    have h : Continuous (fun z : ℝ ↦ 1 - z ^ 2) := by fun_prop
    exact inter_mem (h.continuousAt.eventually (lt_mem_nhds ht))
      ((s t ht).continuousAt.preimage_mem_nhds (hI.mem_nhds hi))
  have bounded : V ⊆ Icc (-1) 1 := by
    rintro t ⟨h, _⟩
    constructor <;> nlinarith
  have sf : ContDiffOn ℝ ∞ (f ∘ expand) V :=
    hf.comp (fun t ht ↦ (s t ht.1).contDiffWithinAt) (fun _ ht ↦ ht.2)
  obtain ⟨w, sw, sp, wp, wz⟩ := damp hv bounded sf
  let g (x : ℝ) := w x * (w x * f (expand x))
  have zero (x : ℝ) (hx : x ∉ V) : g x = 0 := by simp [g, wz x hx]
  have gcompact : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((support_subset_iff'.mpr zero).trans bounded)
  have gpos (x) : 0 ≤ g x := by
    by_cases hx : x ∈ V
    · exact mul_nonneg (wp x hx).le (mul_nonneg (wp x hx).le (pos _ hx.2))
    · exact (zero x hx).ge
  have sc : ContDiff ℝ ∞ compress := by
    have h : ContDiff ℝ ∞ (fun x : ℝ ↦ 1 + x ^ 2) := by fun_prop
    exact contDiff_id.div (h.sqrt fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine undamp hI sc.contDiffOn (sw.comp sc).contDiffOn ?_ ?_
    (compact g (sw.mul sp) gcompact gpos)
  · intro x hx
    exact (wp _ ⟨(compress_props x).1, by rwa [(compress_props x).2]⟩).ne'
  · intro x _
    simp [g, (compress_props x).2, sq, mul_assoc]

end Submersion.Factorization
