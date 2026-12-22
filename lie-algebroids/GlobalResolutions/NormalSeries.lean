module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Normal convergence of the kernel series

The analytic consequences of (9.9) in Lemma 9.5, over an open real parameter chart.
We take the word estimates as input, with constants allowed to depend on the compact
set and the order of differentiation.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.NormalSeries

/-- The polynomial times exponential majorant in (9.9). -/
def majorant (C : ℝ) (B n : ℕ) : ℝ :=
  C * (1 + (n : ℝ)) ^ B * C ^ n / n.factorial

theorem majorant_nonneg {C : ℝ} (hC : 0 ≤ C) (B n : ℕ) : 0 ≤ majorant C B n := by
  unfold majorant
  positivity

/-- Absorb the polynomial into the exponential using `1 + n ≤ 2 ^ n`. -/
theorem summable_majorant {C : ℝ} (hC : 0 ≤ C) (B : ℕ) : Summable (majorant C B) := by
  refine Summable.of_nonneg_of_le (majorant_nonneg hC B) ?_
    ((Real.summable_pow_div_factorial (2 ^ B * C)).mul_left C)
  intro n
  have hpow : 1 + (n : ℝ) ≤ 2 ^ n := by
    rw [add_comm]
    exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  calc
    majorant C B n ≤ C * ((2 : ℝ) ^ n) ^ B * C ^ n / n.factorial := by
      unfold majorant
      gcongr
    _ = C * ((2 ^ B * C) ^ n / n.factorial) := by
      rw [pow_right_comm 2 n B, mul_pow, ← mul_div_assoc, ← mul_assoc]

/-- The total length `n + H + k` of an integrated word only improves the factorial. -/
theorem div_word_factorial_le {a : ℝ} (ha : 0 ≤ a) (n H k : ℕ) :
    a / (n + H + k).factorial ≤ a / n.factorial := by
  refine div_le_div_of_nonneg_left ha (by positivity) ?_
  exact_mod_cast Nat.factorial_le (show n ≤ n + H + k by omega)

variable {X F : Type*} [NormedAddCommGroup F] {K : Set X} {f : ℕ → X → F}

/-- A single pair of constants bounds every summand everywhere on `K`. -/
def FactorialBound (f : ℕ → X → F) (K : Set X) : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧ ∀ n x, x ∈ K → ‖f n x‖ ≤ majorant C B n

namespace FactorialBound

/-- Recover the pointwise estimate from the displayed supremum bound on a compact set. -/
theorem of_sup_norm [TopologicalSpace X] (hK : IsCompact K) (hf : ∀ n, ContinuousOn (f n) K)
    {C : ℝ} (hC : 0 ≤ C) (B : ℕ) (bound : ∀ n, (⨆ x : K, ‖f n x‖) ≤ majorant C B n) :
    FactorialBound f K := by
  refine ⟨C, B, hC, fun n x hx => ?_⟩
  have hb : BddAbove (Set.range (fun y : K => ‖f n y‖)) := by
    refine (hK.bddAbove_image (hf n).norm).mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨y, y.property, rfl⟩
  exact (le_ciSup hb ⟨x, hx⟩).trans (bound n)

/-- Group words by their number of connection inputs. Polynomial counts of words
and polynomial costs of differentiating each word add their exponents. -/
theorem of_words {ι : ℕ → Type*} (words : ∀ n, Finset (ι n)) (term : ∀ n, ι n → X → F)
    (H : ∀ n, ι n → ℕ) (k p q : ℕ) {A D R : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (count : ∀ n, ((words n).card : ℝ) ≤ A * (1 + (n : ℝ)) ^ p)
    (bound : ∀ n i, i ∈ words n → ∀ x ∈ K,
      ‖term n i x‖ ≤ D * (1 + (n : ℝ)) ^ q * R ^ n / (n + H n i + k).factorial) :
    FactorialBound (fun n x => ∑ i ∈ words n, term n i x) K := by
  refine ⟨max (A * D) R, p + q, hR.trans (le_max_right _ _), ?_⟩
  intro n x hx
  calc
    _ ≤ ∑ i ∈ words n, ‖term n i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ words n, D * (1 + (n : ℝ)) ^ q * R ^ n / n.factorial :=
      Finset.sum_le_sum fun i hi =>
        (bound n i hi x hx).trans (div_word_factorial_le (by positivity) n (H n i) k)
    _ = (words n).card * (D * (1 + (n : ℝ)) ^ q * R ^ n / n.factorial) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * (1 + (n : ℝ)) ^ p * (D * (1 + (n : ℝ)) ^ q * R ^ n / n.factorial) :=
      mul_le_mul_of_nonneg_right (count n) (by positivity)
    _ = A * D * (1 + (n : ℝ)) ^ (p + q) * R ^ n / n.factorial := by
      rw [pow_add, ← mul_div_assoc]
      congr 1
      ac_rfl
    _ ≤ majorant (max (A * D) R) (p + q) n := by
      unfold majorant
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _

/-- A bounded number of distinguished slots lets us use a per-slot exponential
bound and charge a polynomial in the full length for distributing derivatives. -/
theorem of_word_lengths {ι : ℕ → Type*} (words : ∀ n, Finset (ι n)) (term : ∀ n, ι n → X → F)
    (H : ∀ n, ι n → ℕ) (k Hmax p q : ℕ) {A D R : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (count : ∀ n, ((words n).card : ℝ) ≤ A * (1 + (n : ℝ)) ^ p)
    (extras : ∀ n i, i ∈ words n → H n i ≤ Hmax)
    (bound : ∀ n i, i ∈ words n → ∀ x ∈ K,
      ‖term n i x‖ ≤ D * (1 + ((n + H n i + k : ℕ) : ℝ)) ^ q * R ^ (n + H n i + k) /
        (n + H n i + k).factorial) :
    FactorialBound (fun n x => ∑ i ∈ words n, term n i x) K := by
  let r := max R 1
  let d := 1 + ((Hmax + k : ℕ) : ℝ)
  have hr : 1 ≤ r := le_max_right _ _
  have hd : 0 ≤ d := by
    unfold d
    positivity
  refine of_words words term H k p q (D := D * d ^ q * r ^ (Hmax + k)) hA
    (by positivity) hR count ?_
  intro n i hi x hx
  have he := extras n i hi
  have hl : 1 + ((n + H n i + k : ℕ) : ℝ) ≤ (1 + (n : ℝ)) * d := by
    unfold d
    exact_mod_cast (show 1 + (n + H n i + k) ≤ (1 + n) * (1 + (Hmax + k)) by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega)
  have hp : R ^ (n + H n i + k) ≤ R ^ n * r ^ (Hmax + k) := by
    rw [Nat.add_assoc, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR n)
    exact (pow_le_pow_left₀ hR (le_max_left R 1) _).trans
      (pow_le_pow_right₀ hr (Nat.add_le_add_right he k))
  refine (bound n i hi x hx).trans ?_
  calc
    _ ≤ D * ((1 + (n : ℝ)) * d) ^ q * (R ^ n * r ^ (Hmax + k)) /
        (n + H n i + k).factorial := by gcongr
    _ = _ := by
      rw [mul_pow]
      congr 1
      ac_rfl

theorem summable_norm (h : FactorialBound f K) {x : X} (hx : x ∈ K) :
    Summable fun n => ‖f n x‖ := by
  obtain ⟨C, B, hC, bound⟩ := h
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bound n x hx)
    (summable_majorant hC B)

/-- Normal convergence, with the real supremum taken over all parameters in `K`. -/
theorem summable_sup_norm (h : FactorialBound f K) :
    Summable fun n => ⨆ x : K, ‖f n x‖ := by
  obtain ⟨C, B, hC, bound⟩ := h
  refine .of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) ?_
    (summable_majorant hC B)
  exact fun n => Real.iSup_le (fun x => bound n x x.property) (majorant_nonneg hC B n)

theorem tendstoUniformlyOn [CompleteSpace F] (h : FactorialBound f K) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, f n x) (fun x => ∑' n, f n x)
      atTop K := by
  obtain ⟨C, B, hC, bound⟩ := h
  exact tendstoUniformlyOn_tsum_nat (summable_majorant hC B) bound

theorem tendstoUniformlyOn_norm (h : FactorialBound f K) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ‖f n x‖)
      (fun x => ∑' n, ‖f n x‖) atTop K := by
  obtain ⟨C, B, hC, bound⟩ := h
  refine tendstoUniformlyOn_tsum_nat (summable_majorant hC B) fun n x hx => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact bound n x hx

variable {R : Type*} [NormedRing R] {u v : ℕ → X → R}

private theorem product_bound (hu : FactorialBound u K) (hv : FactorialBound v K) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧ 0 ≤ M ∧
      ∀ p x, x ∈ K → ‖u p.1 x * v p.2 x‖ ≤ M p := by
  obtain ⟨C, B, hC, ub⟩ := hu
  obtain ⟨D, P, hD, vb⟩ := hv
  refine ⟨fun p => majorant C B p.1 * majorant D P p.2,
    (summable_majorant hC B).mul_of_nonneg (summable_majorant hD P)
      (majorant_nonneg hC B) (majorant_nonneg hD P), ?_, ?_⟩
  · exact fun p => mul_nonneg (majorant_nonneg hC B p.1) (majorant_nonneg hD P p.2)
  · exact fun p x hx => (norm_mul_le _ _).trans
      (mul_le_mul (ub _ x hx) (vb _ x hx) (norm_nonneg _) (majorant_nonneg hC B _))

/-- The double series occurring in products is normally convergent. -/
theorem summable_sup_norm_mul (hu : FactorialBound u K) (hv : FactorialBound v K) :
    Summable fun p : ℕ × ℕ => ⨆ x : K, ‖u p.1 x * v p.2 x‖ := by
  obtain ⟨M, hM, hM₀, bound⟩ := product_bound hu hv
  exact .of_nonneg_of_le (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (fun p => Real.iSup_le (fun x => bound p x x.property) (hM₀ p)) hM

/-- Partial sums over arbitrary finite subsets converge uniformly to the product
of the two output series, preserving the order of multiplication. -/
theorem tendstoUniformlyOn_mul [CompleteSpace R] (hu : FactorialBound u K)
    (hv : FactorialBound v K) :
    TendstoUniformlyOn (fun t : Finset (ℕ × ℕ) => fun x => ∑ p ∈ t, u p.1 x * v p.2 x)
      (fun x => (∑' n, u n x) * ∑' n, v n x) atTop K := by
  obtain ⟨M, hM, _, bound⟩ := product_bound hu hv
  refine (tendstoUniformlyOn_tsum (f := fun p x => u p.1 x * v p.2 x) hM bound).congr_right ?_
  exact fun _ hx => (tsum_mul_tsum_of_summable_norm (hu.summable_norm hx)
    (hv.summable_norm hx)).symm

end FactorialBound

/-! ## Differentiation on an open parameter domain -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F]
  {w : ℕ → E → F} {U L : Set E}

/-- The bounds are local on the parameter chart and may vary with derivative order. -/
def DerivativeBoundsOn (w : ℕ → E → F) (U : Set E) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ m : ℕ,
    FactorialBound (fun n => iteratedFDeriv ℝ m (w n)) K

namespace DerivativeBoundsOn

/-- Continuous derivatives attain bounded norms on compact subsets of the chart. -/
theorem of_sup_norm (hU : IsOpen U) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U)
    (estimate : ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ (C : ℝ) (B : ℕ), 0 ≤ C ∧
      ∀ n, (⨆ x : K, ‖iteratedFDeriv ℝ m (w n) x‖) ≤ majorant C B n) :
    DerivativeBoundsOn w U := by
  intro K hKU hK m
  obtain ⟨C, B, hC, bound⟩ := estimate K hKU hK m
  refine FactorialBound.of_sup_norm hK ?_ hC B bound
  intro n x hx
  exact (((hw n).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt_iteratedFDeriv
    (by simp)).continuousAt.continuousWithinAt

theorem values (h : DerivativeBoundsOn w U) (hLU : L ⊆ U) (hL : IsCompact L) :
    FactorialBound w L := by
  obtain ⟨C, B, hC, bound⟩ := h L hLU hL 0
  refine ⟨C, B, hC, fun n x hx => ?_⟩
  simpa only [norm_iteratedFDeriv_zero] using bound n x hx

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- The next order controls the Fréchet derivatives of the current series.
Compact convergence gives locally uniform convergence on the open chart. -/
theorem hasFDerivAt_tsum_iterated (h : DerivativeBoundsOn w U) (hU : IsOpen U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (m : ℕ) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' n, iteratedFDeriv ℝ m (w n) y)
      (∑' n, fderiv ℝ (iteratedFDeriv ℝ m (w n)) x) x := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun t : Finset ℕ => fun y => ∑ n ∈ t, iteratedFDeriv ℝ m (w n) y)
    (f' := fun t y => ∑ n ∈ t, fderiv ℝ (iteratedFDeriv ℝ m (w n)) y)
    (g' := fun y => ∑' n, fderiv ℝ (iteratedFDeriv ℝ m (w n)) y)
    (l := atTop) hU ?_ ?_ ?_ hx
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK => ?_
    obtain ⟨C, B, hC, bound⟩ := h K hKU hK (m + 1)
    refine tendstoUniformlyOn_tsum (summable_majorant hC B) fun n y hy => ?_
    rw [norm_fderiv_iteratedFDeriv]
    exact bound n y hy
  · intro t y hy
    refine HasFDerivAt.fun_sum fun n _ => ?_
    exact (((hw n).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (by simp)).hasFDerivAt
  · intro y hy
    have h₀ := h {y} (singleton_subset_iff.mpr hy) isCompact_singleton m
    exact (h₀.summable_norm (mem_singleton y)).of_norm.hasSum

/-- Differentiate the sum term by term at every finite order on the open chart. -/
theorem iteratedFDeriv_tsum (h : DerivativeBoundsOn w U) (hU : IsOpen U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m (fun y => ∑' n, w n y))
      (fun x => ∑' n, iteratedFDeriv ℝ m (w n) x) U := by
  induction m with
  | zero =>
    intro x _
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ m ih =>
    intro x hx
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,
      (h.hasFDerivAt_tsum_iterated hU hw m hx).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
      |>.toContinuousLinearEquiv.map_tsum

theorem contDiffOn_tsum (h : DerivativeBoundsOn w U) (hU : IsOpen U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, w n x) U := by
  refine contDiffOn_of_differentiableOn fun m _ => ?_
  have hd : DifferentiableOn ℝ (fun y => ∑' n, iteratedFDeriv ℝ m (w n) y) U :=
    fun _ hx => (h.hasFDerivAt_tsum_iterated hU hw m hx).differentiableAt.differentiableWithinAt
  exact hd.congr fun _ hx =>
    (iteratedFDerivWithin_of_isOpen m hU hx).trans (h.iteratedFDeriv_tsum hU hw m hx)

theorem tendstoUniformlyOn_iteratedFDeriv (h : DerivativeBoundsOn w U) (hU : IsOpen U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hLU : L ⊆ U) (hL : IsCompact L) (m : ℕ) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ m (w n) x)
      (iteratedFDeriv ℝ m (fun x => ∑' n, w n x)) atTop L :=
  (h L hLU hL m).tendstoUniformlyOn.congr_right ((h.iteratedFDeriv_tsum hU hw m).symm.mono hLU)

end DerivativeBoundsOn

/-- Smoothness up to a boundary follows when each point admits a common open chart
for the extended summands with compact-local bounds at every derivative order. -/
theorem contDiffOn_tsum_of_local_extensions [FiniteDimensional ℝ E] [CompleteSpace F]
    {S : Set E}
    (extend : ∀ x ∈ S, ∃ (U : Set E) (g : ℕ → E → F), IsOpen U ∧ x ∈ U ∧
      (∀ n, EqOn (w n) (g n) (S ∩ U)) ∧ (∀ n, ContDiffOn ℝ ∞ (g n) U) ∧
      DerivativeBoundsOn g U) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, w n x) S := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  obtain ⟨U, g, hU, hxU, agree, hg, hb⟩ := extend x hx
  refine ⟨U, hU, hxU, (hb.contDiffOn_tsum hU hg).congr_mono ?_ inter_subset_right⟩
  exact fun _ hy => tsum_congr fun n => agree n hy

end GlobalResolutions.NormalSeries
