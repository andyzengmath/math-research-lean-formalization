module

public import HUnital.Cutoff
public import HUnital.Division
public import HUnital.RapidSequence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Division of flat functions by a function of the base

Let `B` and `P` be real normed spaces of finite dimension and let `C` be a closed subset of `B`. A
smooth function on `B × P` is flat along `C` if all its derivatives vanish at the points of `C × P`.
For countably many such functions `F ℓ` there is one smooth function `ρ ≥ 0` on `B`, flat on `C` and
positive outside `C`, such that all quotients `F ℓ / ρ ^ s`, extended by zero, are smooth and flat
along `C` and have the same supports as the functions `F ℓ` (`exists_flat_divisor`). The function
`ρ` is invariant under every translation which preserves `C`. Hence the same holds for functions on
the quotient of `B` by a subgroup, for example on the circle, if they are regarded as periodic
functions on `B` (`exists_flat_divisor_quotient`).

Lemma A.1 of the paper *Negative algebraic K-theory of smooth kernel algebras* and Lemma 2.17 of the
paper *Coarse stabilization and negative classes for singular foliations*, label
`lem:parameter-flat-division` in both, are the case of finitely many complex functions on `M × ℝᵐ`
with support in `M × K`, where `M` is the line or the circle and `K` is compact.

The proof has three steps. Let `C` be nonempty, otherwise take `ρ = 1`. By the mean value
inequality, a flat function and its derivatives are bounded by multiples of every power of the
distance `d` from `C`, uniformly on bounded sets. So for every function, every order and every `k`,
the suprema of the norm of the derivative over the points of norm at most `k` with `d ≤ 3 / 2 ^ n`
form a rapidly decreasing sequence. By `exists_rapid_divisor` there is one rapidly decreasing
sequence `ε` with all of them in `O(ε ^ N)` for every `N`. Finally `ρ` is the sum of the cutoff
functions at distance `1 / 2 ^ n` with the coefficients `ε n`.
-/

@[expose] public section

open Asymptotics Filter Metric Set Topology
open scoped ContDiff

namespace HUnital

universe u v

/-- The function `f` is flat on `A`: all its derivatives, including `f` itself, vanish on `A`. For a
smooth function this means that all partial derivatives vanish on `A`, see
`isFlatOn_iff_partialDeriv`. The definition does not say that `f` is smooth. Where smoothness is
needed, it is assumed separately or is part of the membership in an ideal, because in Lean a
derivative is zero where it does not exist. -/
def IsFlatOn {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type v}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : X → G) (A : Set X) : Prop :=
  ∀ j : ℕ, ∀ x ∈ A, iteratedFDeriv ℝ j f x = 0

section Estimate

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type v} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

theorem IsFlatOn.eq_zero {f : X → G} {A : Set X} (hf : IsFlatOn f A) {x : X} (hx : x ∈ A) :
    f x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), hf 0 x hx, norm_zero]

theorem IsFlatOn.mono {f : X → G} {A A' : Set X} (hf : IsFlatOn f A) (h : A' ⊆ A) : IsFlatOn f A' :=
  fun j x hx ↦ hf j x (h hx)

theorem IsFlatOn.comp_clm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → G}
    {A : Set X} (hfA : IsFlatOn f A) (hf : ContDiff ℝ ∞ f) (L : Y →L[ℝ] X) :
    IsFlatOn (fun y ↦ f (L y)) (L ⁻¹' A) := by
  intro j y hy
  refine (L.iteratedFDeriv_comp_right hf y (by exact_mod_cast le_top)).trans ?_
  rw [hfA j (L y) hy]
  rfl

/-- A smooth function `f` on a space with the basis `e` is flat on `A` if and only if all partial
derivatives `∂_{i₁} ⋯ ∂_{i_j} f` of all orders `j ≥ 0` vanish on `A`, where `∂_i` is the derivative
in the direction of `e i`. -/
theorem isFlatOn_iff_partialDeriv {κ : Type*} (e : Module.Basis κ ℝ X) {f : X → G}
    (hf : ContDiff ℝ ∞ f) {A : Set X} : IsFlatOn f A ↔
      ∀ (l : List κ), ∀ x ∈ A, l.foldr (fun i g y ↦ fderiv ℝ g y (e i)) f x = 0 := by
  have h (j : ℕ) (v : Fin j → κ) : (List.ofFn v).foldr (fun i g y ↦ fderiv ℝ g y (e i)) f =
      fun x ↦ iteratedFDeriv ℝ j f x fun i ↦ e (v i) := by
    induction j with
    | zero => exact funext fun x ↦ (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := f) (x := x) _).symm
    | succ j ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih]
      funext x
      rw [fderiv_continuousMultilinear_apply_const_apply
        (hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j) x)]
      exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x) fun i ↦ e (v i)).symm
  refine ⟨fun hfA l x hx ↦ ?_, fun hl j x hx ↦ ?_⟩
  · rw [← List.ofFn_get l, h]
    exact congrArg (fun m ↦ m fun i ↦ e (l.get i)) (hfA _ x hx)
  · refine ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ ↦ e) fun v ↦ ?_)
    exact (congrFun (h j v) x).symm.trans (hl _ x hx)

/-- Let `f` be a smooth function on a space of finite dimension which is flat on a nonempty closed
set `A`. On every bounded set, `f` and its derivatives are bounded by multiples of every power of
the distance from `A`. -/
theorem IsFlatOn.exists_norm_iteratedFDeriv_le [FiniteDimensional ℝ X] {A : Set X}
    (hA : IsClosed A) (hA₀ : A.Nonempty) {f : X → G} (hf : ContDiff ℝ ∞ f) (hfA : IsFlatOn f A)
    (R j : ℕ) (k : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ x, ‖x‖ ≤ k → ‖iteratedFDeriv ℝ j f x‖ ≤ c * infDist x A ^ R := by
  induction R generalizing j k with
  | zero =>
    obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : X) k).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).continuousOn
    refine ⟨|c|, abs_nonneg c, fun x hx ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact (hc x (mem_closedBall_zero_iff.2 hx)).trans (le_abs_self c)
  | succ R ih =>
    obtain ⟨a, ha⟩ := hA₀
    obtain ⟨c, hc₀, hc⟩ := ih (j + 1) (2 * k + ‖a‖)
    refine ⟨c, hc₀, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hA.exists_infDist_eq_dist ⟨a, ha⟩ x
    -- the segment from the nearest point `y` to `x`
    have hk : 0 ≤ k := (norm_nonneg x).trans hx
    have hy' : ‖y‖ ≤ 2 * k + ‖a‖ := by
      have h₁ : dist x y ≤ dist x a := hxy ▸ infDist_le_dist_of_mem ha
      have h₂ : dist x a ≤ ‖x‖ + ‖a‖ := dist_eq_norm x a ▸ norm_sub_le x a
      have h₃ : ‖y‖ ≤ ‖x‖ + dist x y := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_norm_add_norm_sub' y x |>.trans (by rw [norm_sub_rev])
      linarith
    have hs₁ : segment ℝ y x ⊆ closedBall 0 (2 * k + ‖a‖) :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_zero_iff.2 hy')
        (mem_closedBall_zero_iff.2 (by linarith [norm_nonneg a]))
    have hs₂ : segment ℝ y x ⊆ closedBall y (dist x y) :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self dist_nonneg)
        (mem_closedBall.2 le_rfl)
    have h := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ j f) (C := c * infDist x A ^ R)
      (fun z _ ↦ (hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)) z)
      (fun z hz ↦ ?_) (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
    · rwa [hfA j y hy, sub_zero, ← dist_eq_norm, ← hxy, mul_assoc, ← pow_succ] at h
    · rw [norm_fderiv_iteratedFDeriv]
      refine (hc z (mem_closedBall_zero_iff.1 (hs₁ hz))).trans ?_
      have h₁ : infDist z A ≤ infDist x A :=
        (infDist_le_dist_of_mem hy).trans (hxy ▸ mem_closedBall.1 (hs₂ hz))
      gcongr
      exact infDist_nonneg

end Estimate

/-- For a nonempty closed set `C` and a positive sequence `ε` which decreases rapidly with respect
to `1 / 2 ^ n`, there is a smooth function `ρ` which is flat on `C` and positive outside `C`, with
`ε n ≤ ρ` at distance at least `3 / 2 ^ (n + 1)` from `C`. -/
theorem exists_sum_cutoff {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B]
    {C : Set B} (hC : IsClosed C) (hC₀ : C.Nonempty) {ε : ℕ → ℝ} (hε₀ : ∀ n, 0 < ε n)
    (hε : ∀ R : ℕ, ε =O[atTop] fun n ↦ ((1 / 2 : ℝ) ^ n) ^ R) :
    ∃ ρ : B → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ C) ∧ IsFlatOn ρ C ∧
      (∀ v, (∀ x, x + v ∈ C ↔ x ∈ C) → ∀ x, ρ (x + v) = ρ x) ∧
      ∀ n x, 3 * (1 / 2) ^ n / 2 ≤ infDist x C → ε n ≤ ρ x := by
  let t (n : ℕ) : ℝ := (1 / 2) ^ n
  have ht₀ (n : ℕ) : 0 < t n := pow_pos one_half_pos n
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one
  have hts : Summable t := summable_geometric_of_lt_one one_half_pos.le one_half_lt_one
  obtain ⟨c, hc⟩ := exists_cutoff B
  choose χ hχ hχ₀ hχ₁ hχ₂ hχ₃ hχ₄ using fun n ↦ hc C (t n) (ht₀ n)
  let f (n : ℕ) (x : B) : ℝ := ε n • χ n x
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := (hχ n).const_smul (ε n)
  -- the derivatives of the terms are bounded by a convergent series
  let w (j n : ℕ) : ℝ := ε n * (c j * (t n)⁻¹ ^ j)
  have hw (j : ℕ) : Summable (w j) := by
    refine summable_of_isBigO_nat hts ?_
    have h : (fun n ↦ ε n * (t n)⁻¹ ^ j) =O[atTop] fun n ↦ t n ^ (j + 1) * (t n)⁻¹ ^ j :=
      (hε (j + 1)).mul (isBigO_refl _ _)
    have h₁ : (fun n ↦ t n ^ (j + 1) * (t n)⁻¹ ^ j) = t := by
      funext n
      rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ (ht₀ n).ne', one_pow, mul_one]
    rw [h₁] at h
    have h₂ : w j = fun n ↦ c j * (ε n * (t n)⁻¹ ^ j) := funext fun n ↦ by ring
    rw [h₂]
    exact h.const_mul_left _
  have hfw (j n : ℕ) (x : B) : ‖iteratedFDeriv ℝ j (f n) x‖ ≤ w j n := by
    have h : iteratedFDeriv ℝ j (f n) x = ε n • iteratedFDeriv ℝ j (χ n) x :=
      iteratedFDeriv_const_smul_apply' ((hχ n).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [h, norm_smul, Real.norm_of_nonneg (hε₀ n).le]
    exact mul_le_mul_of_nonneg_left (hχ₃ n j x) (hε₀ n).le
  have hfs (x : B) : Summable fun n ↦ f n x :=
    .of_norm_bounded (hw 0) fun n ↦ by simpa only [norm_iteratedFDeriv_zero] using hfw 0 n x
  have hf₀ (n : ℕ) (x : B) : 0 ≤ f n x := mul_nonneg (hε₀ n).le (hχ₀ n x)
  let ρ (x : B) : ℝ := ∑' n, f n x
  have hρε (n : ℕ) (x : B) (hx : 3 * t n / 2 ≤ infDist x C) : ε n ≤ ρ x := by
    have h : f n x ≤ ρ x := (hfs x).le_tsum n fun m _ ↦ hf₀ m x
    rwa [show f n x = ε n * χ n x from rfl, hχ₂ n x hx, mul_one] at h
  refine ⟨ρ, contDiff_tsum (N := ⊤) hf (fun j _ ↦ hw j) fun j n x _ ↦ hfw j n x,
    fun x ↦ tsum_nonneg fun n ↦ hf₀ n x, fun x ↦ ⟨fun h ↦ ?_, fun hx ↦ ?_⟩, fun j x hx ↦ ?_,
    fun v hv x ↦ tsum_congr fun n ↦ congrArg (ε n • ·) (hχ₄ n v hv x), hρε⟩
  · by_contra hx
    have h₁ : Tendsto (fun n ↦ 3 * t n / 2) atTop (𝓝 (3 * 0 / 2)) := (ht.const_mul 3).div_const 2
    rw [mul_zero, zero_div] at h₁
    obtain ⟨n, hn⟩ := (h₁.eventually_le_const ((hC.notMem_iff_infDist_pos hC₀).1 hx)).exists
    exact ((hε₀ n).trans_le (hρε n x hn)).ne' h
  · refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    change ε n * χ n x = 0
    rw [hχ₁ n x (by rw [infDist_zero_of_mem hx]; exact (half_pos (ht₀ n)).le), mul_zero]
  · refine (iteratedFDeriv_tsum_apply (N := ⊤) hf (fun j _ ↦ hw j) (fun j n x _ ↦ hfw j n x) le_top
      x).trans ((tsum_congr fun n ↦ ?_).trans tsum_zero)
    -- each term vanishes in a neighborhood of `C`
    have h₁ : f n =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have h₂ : ∀ᶠ y in 𝓝 x, infDist y C < t n / 2 :=
        (continuous_infDist_pt C).continuousAt.eventually_lt_const (by
          change infDist x C < t n / 2
          rw [infDist_zero_of_mem hx]
          exact half_pos (ht₀ n))
      filter_upwards [h₂] with y hy
      change ε n * χ n y = 0
      rw [hχ₁ n y hy.le, mul_zero]
    rw [(h₁.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]

/-- For countably many smooth functions `F ℓ` which are flat along the closed set `C` there is a
smooth function `ρ ≥ 0` on the base which is flat on `C` and positive elsewhere, but vanishes so
slowly that all derivatives of all `F ℓ` are locally `O(ρ ^ N)` for every `N`. -/
theorem exists_slowly_vanishing {B : Type u} {P : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} [Countable ι] {C : Set B}
    (hC : IsClosed C) {F : ι → B × P → G} (hF : ∀ ℓ, ContDiff ℝ ∞ (F ℓ))
    (hFC : ∀ ℓ, IsFlatOn (F ℓ) (C ×ˢ univ)) :
    ∃ ρ : B → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ C) ∧ IsFlatOn ρ C ∧
      (∀ v, (∀ x, x + v ∈ C ↔ x ∈ C) → ∀ x, ρ (x + v) = ρ x) ∧
      ∀ ℓ (j N : ℕ) (p : B × P), iteratedFDeriv ℝ j (F ℓ) =O[𝓝 p] fun q ↦ ρ q.1 ^ N := by
  have hcont (ℓ : ι) (j : ℕ) : Continuous (iteratedFDeriv ℝ j (F ℓ)) :=
    (hF ℓ).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  rcases C.eq_empty_or_nonempty with rfl | hC₀
  · refine ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ zero_le_one, by simp, fun j x hx ↦ hx.elim,
      fun _ _ _ ↦ rfl, fun ℓ j N p ↦ ?_⟩
    simpa only [one_pow] using (hcont ℓ j).continuousAt.isBigO_one ℝ
  -- the scale `t n = 1 / 2 ^ n`
  let t (n : ℕ) : ℝ := (1 / 2) ^ n
  have ht₀ (n : ℕ) : 0 < t n := pow_pos one_half_pos n
  have ht₁ (n : ℕ) : t n ≤ 1 := pow_le_one₀ one_half_pos.le one_half_lt_one.le
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one
  -- bounds of the derivatives by the powers of the distance from `C`
  have hbound (ℓ : ι) (j k R : ℕ) : ∃ c, 0 ≤ c ∧ ∀ p : B × P, ‖p‖ ≤ k →
      ‖iteratedFDeriv ℝ j (F ℓ) p‖ ≤ c * infDist p.1 C ^ R := by
    obtain ⟨c, hc₀, hc⟩ := (hFC ℓ).exists_norm_iteratedFDeriv_le (hC.prod isClosed_univ)
      (hC₀.prod univ_nonempty) (hF ℓ) R j k
    refine ⟨c, hc₀, fun p hp ↦ (hc p hp).trans ?_⟩
    have h : infDist p (C ×ˢ (univ : Set P)) ≤ infDist p.1 C := by
      refine (le_infDist hC₀).2 fun x hx ↦ ?_
      refine (infDist_le_dist_of_mem (mk_mem_prod hx (mem_univ p.2))).trans_eq ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    gcongr
    exact infDist_nonneg
  -- the suprema of the norms of the derivatives over the points of norm at most `k` at distance at
  -- most `3 t n`
  let S (k n : ℕ) : Set (B × P) := {p | ‖p‖ ≤ k ∧ infDist p.1 C ≤ 3 * t n}
  let a (i : ι × ℕ × ℕ) (n : ℕ) : ℝ := ⨆ p : S i.2.2 n, ‖iteratedFDeriv ℝ i.2.1 (F i.1) p‖
  have ha₀ (i : ι × ℕ × ℕ) (n : ℕ) : 0 ≤ a i n := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have ha₁ (ℓ : ι) (j k n : ℕ) (p : B × P) (hp : p ∈ S k n) :
      ‖iteratedFDeriv ℝ j (F ℓ) p‖ ≤ a (ℓ, j, k) n := by
    obtain ⟨c, -, hc⟩ := hbound ℓ j k 0
    refine le_ciSup (f := fun p : S k n ↦ ‖iteratedFDeriv ℝ j (F ℓ) p‖) ⟨c, ?_⟩ ⟨p, hp⟩
    rintro _ ⟨q, rfl⟩
    simpa only [pow_zero, mul_one] using hc q q.2.1
  have ha (i : ι × ℕ × ℕ) (R : ℕ) : a i =O[atTop] fun n ↦ t n ^ R := by
    obtain ⟨c, hc₀, hc⟩ := hbound i.1 i.2.1 i.2.2 R
    refine .of_bound (c * 3 ^ R) (.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (ha₀ i n), Real.norm_of_nonneg (pow_nonneg (ht₀ n).le R), mul_assoc,
      ← mul_pow]
    refine Real.iSup_le (fun p ↦ (hc p p.2.1).trans ?_)
      (mul_nonneg hc₀ (pow_nonneg (mul_nonneg zero_le_three (ht₀ n).le) R))
    gcongr
    · exact infDist_nonneg
    · exact p.2.2
  obtain ⟨ε, hε₀, -, hε, hεa⟩ := exists_rapid_divisor ht₀ ht₁ ht ha
  obtain ⟨ρ, hρ, hρ₀, hρC, hρf, hρv, hρε⟩ := exists_sum_cutoff hC hC₀ hε₀ hε
  refine ⟨ρ, hρ, hρ₀, hρC, hρf, hρv, fun ℓ j N p ↦ ?_⟩
  by_cases hp : p.1 ∈ C
  · obtain ⟨k, hk⟩ := exists_nat_gt ‖p‖
    obtain ⟨b, hb⟩ := (isBigO_nat_atTop_iff fun n h ↦
      absurd h (pow_ne_zero N (hε₀ n).ne')).1 (hεa (ℓ, j, k) N)
    have h₁ : ∀ᶠ q in 𝓝 p, ‖q‖ < k := continuous_norm.continuousAt.eventually_lt_const hk
    have h₂ : ∀ᶠ q : B × P in 𝓝 p, infDist q.1 C < 3 / 2 :=
      ((continuous_infDist_pt C).comp continuous_fst).continuousAt.eventually_lt_const
        (by simp only [Function.comp_apply, infDist_zero_of_mem hp]; norm_num)
    refine .of_bound |b| ?_
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    by_cases hq : q.1 ∈ C
    · rw [hFC ℓ j q (mk_mem_prod hq (mem_univ q.2)), norm_zero]
      positivity
    -- the first `n` with `3 t n / 2 ≤ d`, where `d` is the distance of `q.1` from `C`
    have hexists : ∃ n, 3 * t n / 2 ≤ infDist q.1 C := by
      have h : Tendsto (fun n ↦ 3 * t n / 2) atTop (𝓝 (3 * 0 / 2)) := (ht.const_mul 3).div_const 2
      rw [mul_zero, zero_div] at h
      exact (h.eventually_le_const ((hC.notMem_iff_infDist_pos hC₀).1 hq)).exists
    classical
    let n := Nat.find hexists
    have hn : 3 * t n / 2 ≤ infDist q.1 C := Nat.find_spec hexists
    have hn₀ : n ≠ 0 := by
      intro h
      rw [h, show t 0 = 1 from pow_zero _, mul_one] at hn
      exact hn.not_gt hq₂
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
    have hm' : infDist q.1 C < 3 * t m / 2 := not_le.1 (Nat.find_min hexists (show m < n by omega))
    have hmn : t m = 2 * t n := by
      rw [hm]
      change (1 / 2 : ℝ) ^ m = 2 * (1 / 2) ^ (m + 1)
      ring
    have hqS : q ∈ S k n := ⟨hq₁.le, by rw [hmn] at hm'; linarith⟩
    calc ‖iteratedFDeriv ℝ j (F ℓ) q‖ ≤ a (ℓ, j, k) n := ha₁ ℓ j k n q hqS
      _ ≤ ‖a (ℓ, j, k) n‖ := le_abs_self _
      _ ≤ b * ‖ε n ^ N‖ := hb n
      _ ≤ |b| * ‖ρ q.1 ^ N‖ := by
        rw [Real.norm_of_nonneg (pow_nonneg (hε₀ n).le N),
          Real.norm_of_nonneg (pow_nonneg (hρ₀ q.1) N)]
        have h₃ := hρε n q.1 hn
        have h₄ := (hε₀ n).le
        gcongr
        exact le_abs_self b
  · -- outside `C` the function `ρ` is locally bounded below
    refine ((hcont ℓ j).continuousAt.isBigO_one ℝ).trans ?_
    have h : Tendsto (fun q : B × P ↦ ρ q.1 ^ N) (𝓝 p) (𝓝 (ρ p.1 ^ N)) :=
      ((hρ.continuous.comp continuous_fst).pow N).continuousAt
    have h₁ : 0 < ρ p.1 ^ N := pow_pos ((hρ₀ p.1).lt_of_ne' (mt (hρC p.1).1 hp)) N
    refine (isBigO_const_left_iff_pos_le_norm one_ne_zero).2 ⟨ρ p.1 ^ N / 2, half_pos h₁, ?_⟩
    filter_upwards [h.eventually_const_le (half_lt_self h₁)] with q hq
    exact hq.trans (le_abs_self _)

/-- **Division of flat functions.** Let `C` be a closed subset of `B`, and let `F ℓ` be countably
many smooth functions on `B × P` which are flat along `C × P`. There is one smooth function `ρ ≥ 0`
on `B`, flat on `C` and positive outside `C`, such that for every `s` the quotient `F ℓ / ρ ^ s`,
with the value zero on `C × P`, is smooth and flat along `C × P` and has the same support as `F ℓ`.
If `C` is invariant under a translation of `B`, then so is `ρ`. -/
theorem exists_flat_divisor {B : Type u} {P : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} [Countable ι] {C : Set B}
    (hC : IsClosed C) {F : ι → B × P → G} (hF : ∀ ℓ, ContDiff ℝ ∞ (F ℓ))
    (hFC : ∀ ℓ, IsFlatOn (F ℓ) (C ×ˢ univ)) :
    ∃ ρ : B → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ C) ∧ IsFlatOn ρ C ∧
      (∀ v, (∀ x, x + v ∈ C ↔ x ∈ C) → ∀ x, ρ (x + v) = ρ x) ∧
      ∀ ℓ (s : ℕ), ContDiff ℝ ∞ (fun p : B × P ↦ (ρ p.1 ^ s)⁻¹ • F ℓ p) ∧
        IsFlatOn (fun p : B × P ↦ (ρ p.1 ^ s)⁻¹ • F ℓ p) (C ×ˢ univ) ∧
        Function.support (fun p : B × P ↦ (ρ p.1 ^ s)⁻¹ • F ℓ p) = Function.support (F ℓ) := by
  obtain ⟨ρ, hρ, hρ₀, hρC, hρf, hρv, h⟩ := exists_slowly_vanishing hC hF hFC
  have hr : ContDiff ℝ ∞ fun p : B × P ↦ ρ p.1 := hρ.comp contDiff_fst
  refine ⟨ρ, hρ, hρ₀, hρC, hρf, hρv, fun ℓ s ↦ ⟨contDiff_inv_pow_smul hr (hF ℓ) (h ℓ) s,
    fun j p hp ↦ ?_, Set.ext fun p ↦ ⟨right_ne_zero_of_smul, fun hp ↦ ?_⟩⟩⟩
  · exact (isBigO_iteratedFDeriv_inv_pow_smul hr (hF ℓ) (h ℓ) s j 1 p).eq_zero_imp.self_of_nhds
      (by rw [pow_one]; exact (hρC p.1).2 hp.1)
  · have hpC : p.1 ∉ C := fun h ↦ hp ((hFC ℓ).eq_zero (mk_mem_prod h (mem_univ p.2)))
    exact smul_ne_zero (inv_ne_zero (pow_ne_zero s (mt (hρC p.1).1 hpC))) hp

/-- Division of flat functions without parameters. The supports are not mentioned here. -/
theorem exists_flat_divisor_base {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}
    [Countable ι] {C : Set B} (hC : IsClosed C) {F : ι → B → G} (hF : ∀ ℓ, ContDiff ℝ ∞ (F ℓ))
    (hFC : ∀ ℓ, IsFlatOn (F ℓ) C) :
    ∃ ρ : B → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ C) ∧ IsFlatOn ρ C ∧
      (∀ v, (∀ x, x + v ∈ C ↔ x ∈ C) → ∀ x, ρ (x + v) = ρ x) ∧
      ∀ ℓ (s : ℕ), ContDiff ℝ ∞ (fun x ↦ (ρ x ^ s)⁻¹ • F ℓ x) ∧
        IsFlatOn (fun x ↦ (ρ x ^ s)⁻¹ • F ℓ x) C := by
  obtain ⟨ρ, hρ, hρ₀, hρC, hρf, hρv, h⟩ := exists_flat_divisor (P := ℝ) hC
    (F := fun ℓ p ↦ F ℓ p.1) (fun ℓ ↦ (hF ℓ).comp contDiff_fst) fun ℓ ↦
      ((hFC ℓ).comp_clm (hF ℓ) (ContinuousLinearMap.fst ℝ B ℝ)).mono fun p hp ↦ hp.1
  exact ⟨ρ, hρ, hρ₀, hρC, hρf, hρv, fun ℓ s ↦
    ⟨(h ℓ s).1.comp (ContinuousLinearMap.inl ℝ B ℝ).contDiff,
      ((h ℓ s).2.1.comp_clm (h ℓ s).1 (ContinuousLinearMap.inl ℝ B ℝ)).mono fun x hx ↦
        ⟨hx, mem_univ _⟩⟩⟩

/-- Division of flat functions on the quotient `B ⧸ Γ` by a subgroup, for example on the circle
`AddCircle T = ℝ ⧸ ℤ T`. Here a function on `(B ⧸ Γ) × P` is regarded as a function on `B × P` which
is `Γ`-periodic in the first variable. -/
theorem exists_flat_divisor_quotient {B : Type u} {P : Type v} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}
    [Countable ι] (Γ : AddSubgroup B) {C : Set (B ⧸ Γ)} (hC : IsClosed C)
    {F : ι → (B ⧸ Γ) × P → G} (hF : ∀ ℓ, ContDiff ℝ ∞ fun p : B × P ↦ F ℓ (p.1, p.2))
    (hFC : ∀ ℓ, IsFlatOn (fun p : B × P ↦ F ℓ (p.1, p.2)) ({x : B | (x : B ⧸ Γ) ∈ C} ×ˢ univ)) :
    ∃ ρ : B ⧸ Γ → ℝ, ContDiff ℝ ∞ (fun x : B ↦ ρ x) ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ C) ∧
      IsFlatOn (fun x : B ↦ ρ x) {x : B | (x : B ⧸ Γ) ∈ C} ∧
      ∀ ℓ (s : ℕ), ContDiff ℝ ∞ (fun p : B × P ↦ (ρ p.1 ^ s)⁻¹ • F ℓ (p.1, p.2)) ∧
        IsFlatOn (fun p : B × P ↦ (ρ p.1 ^ s)⁻¹ • F ℓ (p.1, p.2))
          ({x : B | (x : B ⧸ Γ) ∈ C} ×ˢ univ) ∧
        Function.support (fun p : (B ⧸ Γ) × P ↦ (ρ p.1 ^ s)⁻¹ • F ℓ p) =
          Function.support (F ℓ) := by
  obtain ⟨σ, hσ, hσ₀, hσC, hσf, hσv, h⟩ :=
    exists_flat_divisor (hC.preimage QuotientAddGroup.continuous_mk) hF hFC
  let ρ : B ⧸ Γ → ℝ := Quotient.lift σ fun x y hxy ↦ by
    have hv : -x + y ∈ Γ := QuotientAddGroup.leftRel_apply.1 hxy
    have h₁ := hσv (-x + y) (fun z ↦ by
      change ((z + (-x + y) : B) : B ⧸ Γ) ∈ C ↔ (z : B ⧸ Γ) ∈ C
      rw [QuotientAddGroup.mk_add_of_mem z hv]) x
    rw [add_neg_cancel_left] at h₁
    exact h₁.symm
  refine ⟨ρ, hσ, fun x ↦ ?_, fun x ↦ ?_, hσf, fun ℓ s ↦ ⟨(h ℓ s).1, (h ℓ s).2.1, Set.ext ?_⟩⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact hσ₀ x
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact hσC x
  · rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact Set.ext_iff.1 (h ℓ s).2.2 (x, y)

end HUnital
