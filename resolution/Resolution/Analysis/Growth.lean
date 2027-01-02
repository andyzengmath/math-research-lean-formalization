module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.PSeries

/-!
# Sequences of smooth functions with bounds on all derivatives

A sequence of smooth functions on a real normed space has polynomial growth (`PolynomialGrowth`) if
the derivatives of every order are bounded uniformly in the point by a polynomial in the index. It
decays rapidly (`RapidDecay`) if these bounds decrease faster than every negative power of the
index. The product of a rapidly decaying sequence and a sequence of polynomial growth decays rapidly
(`RapidDecay.mul`), and the sum of a rapidly decaying sequence is smooth
(`RapidDecay.contDiff_tsum`).

Sequences of polynomial growth arise from integrals with parameters
(`polynomialGrowth_sum_integral`): the integrand is a fixed function of temperate growth in the
point and in further parameters, and the parameters are bounded by a polynomial in the index. This
uses the bound `norm_iteratedFDeriv_intervalIntegral_le` for the derivatives of an integral with
parameters. The file also contains the temperate growth of finite products
(`hasTemperateGrowth_prod`) and of the inverse of a function which is bounded below by a positive
constant (`hasTemperateGrowth_inv`).
-/

@[expose] public section

noncomputable section

open Function Set
open scoped ContDiff

namespace Resolution

variable {X P F A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedRing A] [NormedAlgebra ℝ A]

/-! ### Partial derivatives and integrals -/

/-- The derivatives in the first variable are bounded by the full derivatives. -/
theorem norm_iteratedFDeriv_left_le {f : X × P → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : X) (p : P) :
    ‖iteratedFDeriv ℝ k (fun x ↦ f (x, p)) x‖ ≤ ‖iteratedFDeriv ℝ k f (x, p)‖ := by
  have shift : (fun x ↦ f (x, p)) =
      (fun q ↦ f (q + (0, p))) ∘ ContinuousLinearMap.inl ℝ X P := by
    ext x
    simp
  have smooth : ContDiff ℝ ∞ fun q ↦ f (q + (0, p)) := hf.comp (contDiff_id.add contDiff_const)
  rw [shift, ContinuousLinearMap.iteratedFDeriv_comp_right _ smooth x (by simp),
    iteratedFDeriv_comp_add_right]
  refine ((iteratedFDeriv ℝ k f _).norm_compContinuousLinearMap_le _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ContinuousLinearMap.inl_apply,
    Prod.mk_add_mk, add_zero, zero_add]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ X P))

/-- The derivatives of an integral with parameters are bounded by the supremum of the derivatives of
the integrand times the length of the interval. -/
theorem norm_iteratedFDeriv_intervalIntegral_le (a b : ℝ) {C : ℝ} (k : ℕ) {f : X × ℝ → F}
    (hf : ContDiff ℝ ∞ f) {x : X}
    (bound : ∀ θ ∈ uIoc a b, ‖iteratedFDeriv ℝ k (fun x ↦ f (x, θ)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun x ↦ ∫ θ in a..b, f (x, θ)) x‖ ≤ C * |b - a| := by
  induction k generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at bound ⊢
    exact intervalIntegral.norm_integral_le_of_norm_le_const bound
  | succ k ih =>
    have deriv : fderiv ℝ (fun x ↦ ∫ θ in a..b, f (x, θ)) =
        fun x ↦ ∫ θ in a..b, fderiv ℝ (fun x ↦ f (x, θ)) x := by
      ext1 x
      exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := fun x θ ↦ f (x, θ))
        Filter.univ_mem (hf.of_le (by simp)).contDiffOn).fderiv
    rw [← norm_iteratedFDeriv_fderiv, deriv]
    refine ih (f := fun q ↦ fderiv ℝ (fun x ↦ f (x, q.2)) q.1) ?_ fun θ hθ ↦ ?_
    · have swap : ContDiff ℝ ∞ (uncurry fun (q : X × ℝ) (x : X) ↦ f (x, q.2)) :=
        hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
      exact ContDiff.fderiv swap contDiff_fst (by simp)
    · simpa only [norm_iteratedFDeriv_fderiv] using bound θ hθ

/-! ### Functions of temperate growth -/

/-- The first component of a function of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_fst {f : X → P × F} (hf : f.HasTemperateGrowth) :
    HasTemperateGrowth fun x ↦ (f x).1 :=
  (ContinuousLinearMap.fst ℝ P F).hasTemperateGrowth.comp hf

/-- The second component of a function of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_snd {f : X → P × F} (hf : f.HasTemperateGrowth) :
    HasTemperateGrowth fun x ↦ (f x).2 :=
  (ContinuousLinearMap.snd ℝ P F).hasTemperateGrowth.comp hf

/-- The coordinates of a function of temperate growth have temperate growth. -/
theorem hasTemperateGrowth_apply {ι : Type} [Fintype ι] {f : X → ι → F}
    (hf : f.HasTemperateGrowth) (i : ι) : HasTemperateGrowth fun x ↦ f x i :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ F) i).hasTemperateGrowth.comp hf

/-- A finite product of functions of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_prod {A ι : Type} [NormedCommRing A] [NormedAlgebra ℝ A] {s : Finset ι}
    {f : ι → X → A} (hf : ∀ i ∈ s, (f i).HasTemperateGrowth) :
    HasTemperateGrowth fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).fun_mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- If a function of temperate growth is bounded below by a positive constant, then its inverse has
temperate growth. -/
theorem hasTemperateGrowth_inv {f : X → ℝ} (hf : f.HasTemperateGrowth) {c : ℝ} (hc : 0 < c)
    (le : ∀ x, c ≤ f x) : HasTemperateGrowth fun x ↦ (f x)⁻¹ := by
  have half : 0 < c / 2 := by positivity
  have pos : ∀ x ∈ Ioi (c / 2), x ≠ 0 := fun x hx ↦ (half.trans hx).ne'
  refine HasTemperateGrowth.comp' (g := Inv.inv) (t := Ioi (c / 2)) ?_ isOpen_Ioi.uniqueDiffOn
    (fun x hx ↦ (contDiffAt_inv ℝ (pos x hx)).contDiffWithinAt) (fun N ↦ ?_) hf
  · rintro _ ⟨x, rfl⟩
    exact (half_lt_self hc).trans_le (le x)
  · refine ⟨0, ∑ n ∈ Finset.range (N + 1), n.factorial * (c / 2)⁻¹ ^ (n + 1), by positivity,
      fun n hn x hx ↦ ?_⟩
    have hx' : 0 < x := half.trans hx
    rw [pow_zero, mul_one, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen isOpen_Ioi hx, iteratedDeriv_eq_iterate, iter_deriv_inv,
      norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_natCast]
    have term : ‖x ^ (-1 - (n : ℤ))‖ ≤ (c / 2)⁻¹ ^ (n + 1) := by
      rw [show -1 - (n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        norm_inv, norm_pow, Real.norm_of_nonneg hx'.le, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ half (le_of_lt hx)) _
    refine (mul_le_mul_of_nonneg_left term (by positivity)).trans ?_
    exact Finset.single_le_sum (f := fun n : ℕ ↦ (n.factorial : ℝ) * (c / 2)⁻¹ ^ (n + 1))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-! ### Sequences of smooth functions -/

/-- A sequence of smooth functions has **polynomial growth** if the derivatives of every order are
bounded by a polynomial in the index, uniformly in the point. -/
structure PolynomialGrowth (u : ℕ → X → F) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ n, ContDiff ℝ ∞ (u n)
  /-- The derivatives of order `k` are bounded by `C (n + 1) ^ m`. -/
  bound : ∀ k : ℕ, ∃ (C : ℝ) (m : ℕ), ∀ n x, ‖iteratedFDeriv ℝ k (u n) x‖ ≤ C * (n + 1) ^ m

/-- A sequence of smooth functions **decays rapidly** if the derivatives of every order, multiplied
by any power of the index, are bounded uniformly in the index and in the point. -/
structure RapidDecay (u : ℕ → X → F) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ n, ContDiff ℝ ∞ (u n)
  /-- The derivatives of order `k` are bounded by `C (n + 1) ^ (-m)`. -/
  bound : ∀ k m : ℕ, ∃ C : ℝ, ∀ n x, ‖iteratedFDeriv ℝ k (u n) x‖ * (n + 1) ^ m ≤ C

/-- The sum of a rapidly decaying sequence of smooth functions is smooth. -/
theorem RapidDecay.contDiff_tsum [CompleteSpace F] {u : ℕ → X → F} (hu : RapidDecay u) :
    ContDiff ℝ ∞ fun x ↦ ∑' n, u n x := by
  choose C hC using fun k ↦ hu.bound k 2
  refine _root_.contDiff_tsum (N := (⊤ : ℕ∞)) hu.contDiff
    (v := fun k n ↦ C k * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) (fun k _ ↦ ?_) fun k n x _ ↦ ?_
  · exact ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa using hC k n x

/-- The series of a rapidly decaying sequence of smooth functions converges at every point. -/
theorem RapidDecay.summable [CompleteSpace F] {u : ℕ → X → F} (hu : RapidDecay u) (x : X) :
    Summable fun n ↦ u n x := by
  obtain ⟨C, hC⟩ := hu.bound 0 2
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ?_ fun n ↦ ?_
  · exact ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa using hC n x

/-- The product of a rapidly decaying sequence and a sequence of polynomial growth decays
rapidly. -/
theorem RapidDecay.mul {u v : ℕ → X → A} (hu : RapidDecay u) (hv : PolynomialGrowth v) :
    RapidDecay fun n x ↦ u n x * v n x := by
  refine ⟨fun n ↦ (hu.contDiff n).mul (hv.contDiff n), fun k m ↦ ?_⟩
  choose B l hB using hv.bound
  choose C hC using hu.bound
  refine ⟨∑ i ∈ Finset.range (k + 1), k.choose i * C i (m + l (k - i)) * B (k - i),
    fun n x ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_mul_le (hu.contDiff n) (hv.contDiff n) x
    (by simp)) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have nonneg : 0 ≤ B (k - i) := by
    have := (norm_nonneg _).trans (hB (k - i) 0 x)
    simpa using this
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (u n) x‖ * ‖iteratedFDeriv ℝ (k - i) (v n) x‖ *
        (n + 1) ^ m
      ≤ (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (u n) x‖ * (B (k - i) * (n + 1) ^ l (k - i)) *
        (n + 1) ^ m := by
        gcongr
        exact hB (k - i) n x
    _ = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i (u n) x‖ * (n + 1) ^ (m + l (k - i))) *
        B (k - i) := by rw [pow_add]; ring
    _ ≤ _ := by
        gcongr
        exact hC i (m + l (k - i)) n x

/-- A rapidly decaying sequence decays rapidly after multiplication with a bounded sequence of real
numbers. -/
theorem RapidDecay.smul {u : ℕ → X → F} (hu : RapidDecay u) {w : ℕ → ℝ} {c : ℝ}
    (hw : ∀ n, |w n| ≤ c) : RapidDecay fun n x ↦ w n • u n x := by
  refine ⟨fun n ↦ contDiff_const.smul (hu.contDiff n), fun k m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hu.bound k m
  refine ⟨c * C, fun n x ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply' ((hu.contDiff n).of_le (by simp)).contDiffAt, norm_smul,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (hw n) (hC n x) (by positivity) ((abs_nonneg _).trans (hw n))

/-- A rapidly decaying sequence decays rapidly after composition with a linear map on the
source. -/
theorem RapidDecay.comp_right {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℕ → X → F} (hu : RapidDecay u) (L : Y →L[ℝ] X) : RapidDecay fun n y ↦ u n (L y) := by
  refine ⟨fun n ↦ (hu.contDiff n).comp L.contDiff, fun k m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hu.bound k m
  refine ⟨C * ‖L‖ ^ k, fun n y ↦ ?_⟩
  have le := (iteratedFDeriv ℝ k (u n) (L y)).norm_compContinuousLinearMap_le fun _ ↦ L
  rw [← L.iteratedFDeriv_comp_right (hu.contDiff n) y (by simp), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at le
  calc _ ≤ ‖iteratedFDeriv ℝ k (u n) (L y)‖ * ‖L‖ ^ k * (n + 1) ^ m := by
        gcongr
        exact le
    _ = ‖iteratedFDeriv ℝ k (u n) (L y)‖ * (n + 1) ^ m * ‖L‖ ^ k := by ring
    _ ≤ _ := by
        gcongr
        exact hC n (L y)

/-- A rapidly decaying sequence decays rapidly after composition with a linear map on the
target. -/
theorem RapidDecay.comp_left {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℕ → X → F} (hu : RapidDecay u) (L : F →L[ℝ] G) : RapidDecay fun n x ↦ L (u n x) := by
  refine ⟨fun n ↦ L.contDiff.comp (hu.contDiff n), fun k m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hu.bound k m
  refine ⟨‖L‖ * C, fun n x ↦ ?_⟩
  have le := L.norm_iteratedFDeriv_comp_left (n := k) (hu.contDiff n).contDiffAt
    (x := x) (by simp)
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (u n) x‖ * (n + 1) ^ m := by
        gcongr
        exact le
    _ = ‖L‖ * (‖iteratedFDeriv ℝ k (u n) x‖ * (n + 1) ^ m) := by ring
    _ ≤ _ := by
        gcongr
        exact hC n x

/-- Let `G` be a function of temperate growth on `X × P` which vanishes for `x` outside of a compact
set. Consider for every index `n` finitely many integrals of `G` along smooth paths in `P`. If the
number of the paths and the norms of their points are bounded by a polynomial in `n`, then the sums
of these integrals form a sequence of polynomial growth. -/
theorem polynomialGrowth_sum_integral {ι : Type} {G : X × P → F} (hG : G.HasTemperateGrowth)
    {S : Set X} (hS : IsCompact S) (supp : ∀ x ∉ S, ∀ p, G (x, p) = 0) (T : ℕ → Finset ι)
    {γ : ℕ → ι → ℝ → P} (hγ : ∀ n i, ContDiff ℝ ∞ (γ n i)) (a b : ℝ) {C : ℝ} {m : ℕ}
    (card : ∀ n, ((T n).card : ℝ) ≤ C * (n + 1) ^ m)
    (le : ∀ n, ∀ i ∈ T n, ∀ θ ∈ uIoc a b, ‖γ n i θ‖ ≤ C * (n + 1) ^ m) :
    PolynomialGrowth fun n x ↦ ∑ i ∈ T n, ∫ θ in a..b, G (x, γ n i θ) := by
  have smooth (n : ℕ) (i : ι) : ContDiff ℝ ∞ fun q : X × ℝ ↦ G (q.1, γ n i q.2) :=
    hG.1.comp (contDiff_fst.prodMk ((hγ n i).comp contDiff_snd))
  have smooth' (n : ℕ) (i : ι) : ContDiff ℝ ∞ fun x ↦ ∫ θ in a..b, G (x, γ n i θ) :=
    ContDiff.parametric_intervalIntegral (f := fun q : X × ℝ ↦ G (q.1, γ n i q.2)) (smooth n i)
  have nonneg : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (card 0)
  obtain ⟨r, hr, inside⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ S, ‖x‖ ≤ r := by
    obtain ⟨r, hr⟩ := hS.isBounded.exists_norm_le
    exact ⟨max r 0, le_max_right _ _, fun x hx ↦ (hr x hx).trans (le_max_left _ _)⟩
  refine ⟨fun n ↦ ContDiff.sum fun i _ ↦ smooth' n i, fun k ↦ ?_⟩
  obtain ⟨l, D, hD⟩ := hG.2 k
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0)
  refine ⟨C * (D * (1 + r + C) ^ l * |b - a|), m + m * l, fun n x ↦ ?_⟩
  have one : (1 : ℝ) ≤ (n + 1) ^ m := one_le_pow₀ (by simp)
  have bound (i : ι) (hi : i ∈ T n) : ‖iteratedFDeriv ℝ k (fun x ↦ ∫ θ in a..b, G (x, γ n i θ)) x‖ ≤
      D * (1 + r + C) ^ l * (n + 1) ^ (m * l) * |b - a| := by
    refine norm_iteratedFDeriv_intervalIntegral_le a b k (smooth n i) fun θ hθ ↦ ?_
    by_cases hx : x ∈ S
    · refine (norm_iteratedFDeriv_left_le hG.1 k x (γ n i θ)).trans ((hD _).trans ?_)
      rw [pow_mul, mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ l) hD0
      have h₁ := inside x hx
      have h₂ := le n i hi θ hθ
      have h₃ : ‖(x, γ n i θ)‖ ≤ ‖x‖ + ‖γ n i θ‖ :=
        max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left one (add_nonneg zero_le_one hr)]
    · have near : (fun x ↦ G (x, γ n i θ)) =ᶠ[nhds x] 0 := by
        filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy using supp y hy _
      rw [(near.iteratedFDeriv ℝ k).eq_of_nhds]
      rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  rw [iteratedFDeriv_fun_sum_apply fun i _ ↦ ((smooth' n i).of_le (by simp)).contDiffAt]
  calc _ ≤ ∑ i ∈ T n, D * (1 + r + C) ^ l * (n + 1) ^ (m * l) * |b - a| :=
        norm_sum_le_of_le _ bound
    _ = (T n).card * (D * (1 + r + C) ^ l * (n + 1) ^ (m * l) * |b - a|) := by simp
    _ ≤ C * (n + 1) ^ m * (D * (1 + r + C) ^ l * (n + 1) ^ (m * l) * |b - a|) := by
        gcongr
        exact card n
    _ = _ := by rw [pow_add]; ring

end Resolution
