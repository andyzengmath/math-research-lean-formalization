module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Analytic coordinate annihilators

`convergentSeries σ` is the ring `ℝ{x}` of convergent real power series in the variables `σ`. For
finitely many variables it is isomorphic to the ring of germs of real analytic functions at the
origin (`analyticGermEquiv` in `Resolution.Monics.AnalyticGerms`). Let `g_j` be convergent power
series in parameters `T` and normal variables `x`, and suppose that the ideal of the series
`g_j (0, x)` in `ℝ{x}` contains a power of the maximal ideal. Then `ℝ{T, x} / (g)` is a finite
`ℝ{T}`-module, and for every normal variable `x_i` the ideal `(g)` contains a monic polynomial in
`x_i` with coefficients in `ℝ{T}` (Lemma B.1 of the paper). The statement for germs of functions is
`analyticGerm_coordinate_monics` in `Resolution.Monics.AnalyticMain`.

The proof is a division with remainder. At `T = 0` the powers `x_i ^ N` belong to the ideal, so for
suitable elements `p_i` of the ideal all monomials of `h_i = x_i ^ N - p_i` contain a parameter.
The division of a power series by the `h_i` is a contraction for the weighted sum of the
absolute values of the coefficients, if the radius of the parameters is small.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPowerSeries Topology
open scoped ENNReal NNReal

namespace Resolution

section Norm

variable {σ : Type*}

/-- The sum of the absolute values of the coefficients of a power series, with weights `W`. -/
def coeffNorm (W : (σ →₀ ℕ) → ℝ≥0∞) (F : MvPowerSeries σ ℝ) : ℝ≥0∞ := ∑' d, ‖coeff d F‖ₑ * W d

theorem coeffNorm_mono {W W' : (σ →₀ ℕ) → ℝ≥0∞} (h : ∀ d, W d ≤ W' d) (F : MvPowerSeries σ ℝ) :
    coeffNorm W F ≤ coeffNorm W' F :=
  tsum_le_tsum fun d ↦ by gcongr; exact h d

theorem coeffNorm_add_le (W : (σ →₀ ℕ) → ℝ≥0∞) (F G : MvPowerSeries σ ℝ) :
    coeffNorm W (F + G) ≤ coeffNorm W F + coeffNorm W G := by
  rw [coeffNorm, coeffNorm, coeffNorm, ← tsum_add]
  refine tsum_le_tsum fun d ↦ ?_
  rw [map_add, ← add_mul]
  gcongr
  exact eNorm_add_le _ _

theorem coeffNorm_sub_le (W : (σ →₀ ℕ) → ℝ≥0∞) (F G : MvPowerSeries σ ℝ) :
    coeffNorm W (F - G) ≤ coeffNorm W F + coeffNorm W G := by
  refine (coeffNorm_add_le W F (-G)).trans_eq' (by rw [sub_eq_add_neg]) |>.trans_eq ?_
  simp [coeffNorm]

theorem coeffNorm_sum_le {ι : Type*} (W : (σ →₀ ℕ) → ℝ≥0∞) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℝ) : coeffNorm W (∑ i ∈ s, F i) ≤ ∑ i ∈ s, coeffNorm W (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (coeffNorm_add_le W _ _).trans (by gcongr)

theorem coeffNorm_mul_le {W : (σ →₀ ℕ) → ℝ≥0∞} (hW : ∀ d e, W (d + e) = W d * W e)
    (F G : MvPowerSeries σ ℝ) : coeffNorm W (F * G) ≤ coeffNorm W F * coeffNorm W G := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (σ →₀ ℕ) × (σ →₀ ℕ) → ℝ≥0∞,
    ∀ p, f p = (‖coeff p.1 F‖ₑ * W p.1) * (‖coeff p.2 G‖ₑ * W p.2) := ⟨_, fun _ ↦ rfl⟩
  have term (d : σ →₀ ℕ) : ‖coeff d (F * G)‖ₑ * W d ≤ ∑' x : antidiagonal d, f x.1 := by
    rw [Finset.tsum_subtype (antidiagonal d) f, coeff_mul]
    calc _ ≤ (∑ x ∈ antidiagonal d, ‖coeff x.1 F * coeff x.2 G‖ₑ) * W d := by
          gcongr
          exact eNorm_sum_le _ _
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hf, ← mem_antidiagonal.mp hx, hW, eNorm_mul]
          ring
  calc coeffNorm W (F * G) ≤ ∑' d, ∑' x : antidiagonal d, f x.1 := tsum_le_tsum term
    _ = ∑' x : (Σ d : σ →₀ ℕ, antidiagonal d), f x.2.1 :=
        (tsum_sigma' fun x : (Σ d : σ →₀ ℕ, antidiagonal d) ↦ f x.2.1).symm
    _ = ∑' p, f p := HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f
    _ = _ := by
        rw [tsum_prod']
        simp only [hf, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, coeffNorm]

/-- The equation `G = F + H G` has a solution if `H` halves the norm. -/
theorem exists_eq_add_of_contraction {W : (σ →₀ ℕ) → ℝ≥0∞} (pos : ∀ d, W d ≠ 0)
    {H : MvPowerSeries σ ℝ →ₗ[ℝ] MvPowerSeries σ ℝ}
    (small : ∀ F, coeffNorm W (H F) ≤ 2⁻¹ * coeffNorm W F) {F : MvPowerSeries σ ℝ}
    (hF : coeffNorm W F ≠ ∞) : ∃ G, coeffNorm W G ≠ ∞ ∧ G = F + H G := by
  let A (k : ℕ) : MvPowerSeries σ ℝ := (H ^ k) F
  have start : A 0 = F := by simp [A]
  have step (k : ℕ) : A (k + 1) = H (A k) := by simp [A, pow_succ']
  have bound (k : ℕ) : coeffNorm W (A k) ≤ 2⁻¹ ^ k * coeffNorm W F := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [step, pow_succ', mul_assoc]
      exact (small _).trans (by gcongr)
  have total (n : ℕ) : ∑' k, coeffNorm W (A (k + n)) ≤ 2⁻¹ ^ n * (2 * coeffNorm W F) := by
    calc _ ≤ ∑' k, 2⁻¹ ^ n * (2⁻¹ ^ k * coeffNorm W F) := by
          refine tsum_le_tsum fun k ↦ (bound _).trans_eq ?_
          rw [pow_add]
          ring
      _ = _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
            ENNReal.one_sub_inv_two, inv_inv]
  have finite (n : ℕ) : 2⁻¹ ^ n * (2 * coeffNorm W F) ≠ ∞ := by finiteness
  have summable (d : σ →₀ ℕ) : Summable fun k ↦ coeff d (A k) := by
    refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp fun top ↦ ?_)
    refine finite 0 (top_le_iff.mp ?_)
    calc ∞ = (∑' k, ‖coeff d (A k)‖ₑ) * W d := by
          rw [show ∑' k, ‖coeff d (A k)‖ₑ = ∞ from top, ENNReal.top_mul (pos d)]
      _ = ∑' k, ‖coeff d (A k)‖ₑ * W d := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' k, coeffNorm W (A (k + 0)) :=
          tsum_le_tsum fun k ↦ le_tsum (fun d ↦ ‖coeff d (A k)‖ₑ * W d) d
      _ ≤ _ := total 0
  let G : MvPowerSeries σ ℝ := fun d ↦ ∑' k, coeff d (A k)
  have coeffG (d : σ →₀ ℕ) : coeff d G = ∑' k, coeff d (A k) := rfl
  have tail (n : ℕ) : coeffNorm W (G - ∑ k ∈ range n, A k) ≤ 2⁻¹ ^ n * (2 * coeffNorm W F) := by
    calc _ ≤ ∑' d, ∑' k, ‖coeff d (A (k + n))‖ₑ * W d := by
          refine tsum_le_tsum fun d ↦ ?_
          rw [ENNReal.tsum_mul_right, map_sub, map_sum, coeffG,
            ← (summable d).sum_add_tsum_nat_add n, add_sub_cancel_left]
          gcongr
          exact eNorm_tsum_le_tsum_eNorm
      _ = ∑' k, coeffNorm W (A (k + n)) := tsum_comm
      _ ≤ _ := total n
  refine ⟨G, ne_top_of_le_ne_top (finite 0) (by simpa using tail 0), ?_⟩
  have le (n : ℕ) : coeffNorm W (G - (F + H G)) ≤ 2⁻¹ ^ n * (2 * coeffNorm W F) := by
    have split : G - (F + H G) =
        (G - ∑ k ∈ range (n + 1), A k) - H (G - ∑ k ∈ range n, A k) := by
      rw [map_sub, map_sum, sum_range_succ', start]
      simp only [step]
      abel
    rw [split]
    calc _ ≤ _ := coeffNorm_sub_le W _ _
      _ ≤ 2⁻¹ ^ (n + 1) * (2 * coeffNorm W F) + 2⁻¹ * (2⁻¹ ^ n * (2 * coeffNorm W F)) :=
          add_le_add (tail _) ((small _).trans (by gcongr; exact tail n))
      _ = (2⁻¹ + 2⁻¹) * (2⁻¹ ^ n * (2 * coeffNorm W F)) := by ring
      _ = _ := by rw [ENNReal.inv_two_add_inv_two, one_mul]
  have limit : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n * (2 * coeffNorm W F)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      (Or.inr (by simpa using finite 0))
  have zero : coeffNorm W (G - (F + H G)) = 0 :=
    le_antisymm (ge_of_tendsto' limit le) zero_le
  refine sub_eq_zero.mp (MvPowerSeries.ext fun d ↦ ?_)
  simpa [pos d] using tsum_eq_zero_iff.mp zero d

end Norm

section Ring

variable {σ τ : Type*}

theorem coeffNorm_radius_ne_top {r : ℝ≥0} {F : MvPowerSeries σ ℝ} :
    coeffNorm (fun d ↦ (r : ℝ≥0∞) ^ d.degree) F ≠ ∞ ↔
      Summable fun d : σ →₀ ℕ ↦ |coeff d F| * (r : ℝ) ^ d.degree := by
  have term (d : σ →₀ ℕ) : ‖coeff d F‖ₑ * (r : ℝ≥0∞) ^ d.degree =
      ((‖coeff d F‖₊ * r ^ d.degree : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_pow]
    rfl
  simp only [coeffNorm, term, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe,
    NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs]

theorem radius_add (r : ℝ≥0∞) (d e : σ →₀ ℕ) :
    r ^ (d + e).degree = r ^ d.degree * r ^ e.degree := by
  rw [map_add, pow_add]

/-- Two convergent power series converge with a common radius. -/
private theorem exists_common_radius {F G : MvPowerSeries σ ℝ}
    (hF : ∃ r : ℝ, 0 < r ∧ Summable fun d : σ →₀ ℕ ↦ |coeff d F| * r ^ d.degree)
    (hG : ∃ r : ℝ, 0 < r ∧ Summable fun d : σ →₀ ℕ ↦ |coeff d G| * r ^ d.degree) :
    ∃ r : ℝ≥0, 0 < r ∧ coeffNorm (fun d ↦ (r : ℝ≥0∞) ^ d.degree) F ≠ ∞ ∧
      coeffNorm (fun d ↦ (r : ℝ≥0∞) ^ d.degree) G ≠ ∞ := by
  obtain ⟨r, hr, hF⟩ := hF
  obtain ⟨t, ht, hG⟩ := hG
  lift r to ℝ≥0 using hr.le
  lift t to ℝ≥0 using ht.le
  rw [← coeffNorm_radius_ne_top] at hF hG
  refine ⟨min r t, lt_min hr ht, ne_top_of_le_ne_top hF ?_, ne_top_of_le_ne_top hG ?_⟩ <;>
    refine coeffNorm_mono (fun d ↦ ?_) _ <;> gcongr
  exacts [min_le_left _ _, min_le_right _ _]

/-- The ring of convergent real power series in the variables `σ`. A series converges if it is
absolutely summable on some polydisc: `∑ |F_d| r ^ |d| < ∞` for some `r > 0`. -/
def convergentSeries (σ : Type*) : Subalgebra ℝ (MvPowerSeries σ ℝ) where
  carrier := {F | ∃ r : ℝ, 0 < r ∧ Summable fun d : σ →₀ ℕ ↦ |coeff d F| * r ^ d.degree}
  mul_mem' {F G} hF hG := by
    obtain ⟨r, hr, normF, normG⟩ := exists_common_radius hF hG
    exact ⟨r, hr, coeffNorm_radius_ne_top.mp (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top normF normG) (coeffNorm_mul_le (radius_add _) F G))⟩
  add_mem' {F G} hF hG := by
    obtain ⟨r, hr, normF, normG⟩ := exists_common_radius hF hG
    exact ⟨r, hr, coeffNorm_radius_ne_top.mp (ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨normF, normG⟩) (coeffNorm_add_le _ F G))⟩
  algebraMap_mem' c := by
    classical
    refine ⟨1, one_pos, summable_of_hasFiniteSupport
      ((Set.finite_singleton 0).subset fun d hd ↦ ?_)⟩
    by_contra h
    refine hd ?_
    simp [MvPowerSeries.algebraMap_apply, coeff_C, show d ≠ 0 from h]

theorem mem_convergentSeries {F : MvPowerSeries σ ℝ} : F ∈ convergentSeries σ ↔
    ∃ r : ℝ≥0, 0 < r ∧ coeffNorm (fun d ↦ (r : ℝ≥0∞) ^ d.degree) F ≠ ∞ := by
  constructor
  · rintro ⟨r, hr, h⟩
    lift r to ℝ≥0 using hr.le
    exact ⟨r, hr, coeffNorm_radius_ne_top.mpr h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, coeffNorm_radius_ne_top.mp h⟩

theorem monomial_mem_convergentSeries (d : σ →₀ ℕ) (c : ℝ) :
    monomial d c ∈ convergentSeries σ := by
  classical
  refine ⟨1, one_pos, summable_of_hasFiniteSupport ((Set.finite_singleton d).subset fun e he ↦ ?_)⟩
  by_contra h
  refine he ?_
  simp [coeff_monomial, show e ≠ d from h]

/-- The coordinate functions as convergent power series. -/
def coordinateSeries (i : σ) : convergentSeries σ :=
  ⟨X i, monomial_mem_convergentSeries _ 1⟩

theorem rename_mem_convergentSeries (e : σ ↪ τ) {F : MvPowerSeries σ ℝ}
    (hF : F ∈ convergentSeries σ) : rename e F ∈ convergentSeries τ := by
  rw [mem_convergentSeries] at hF ⊢
  obtain ⟨r, hr, h⟩ := hF
  refine ⟨r, hr, ?_⟩
  convert h using 1
  rw [coeffNorm, ← (Finsupp.embDomain_injective e).tsum_eq fun d hd ↦ ?_]
  · refine tsum_congr fun d ↦ ?_
    rw [coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  · by_contra h
    refine hd ?_
    simp only
    rw [coeff_rename_eq_zero, eNorm_zero, zero_mul]
    rintro ⟨x, rfl⟩
    exact h ⟨x, Finsupp.embDomain_eq_mapDomain e x⟩

theorem killCompl_mem_convergentSeries (e : σ ↪ τ) {F : MvPowerSeries τ ℝ}
    (hF : F ∈ convergentSeries τ) : killCompl e F ∈ convergentSeries σ := by
  rw [mem_convergentSeries] at hF ⊢
  obtain ⟨r, hr, h⟩ := hF
  refine ⟨r, hr, ne_top_of_le_ne_top h (le_of_eq_of_le (tsum_congr fun d ↦ ?_)
    (tsum_comp_le_tsum_of_injective (Finsupp.embDomain_injective e)
      fun d ↦ ‖coeff d F‖ₑ * (r : ℝ≥0∞) ^ d.degree))⟩
  rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- Convergent power series in the parameters `τ` as series in the parameters and the normal
variables `σ`. -/
def parameterSeries (τ σ : Type*) : convergentSeries τ →ₐ[ℝ] convergentSeries (τ ⊕ σ) :=
  ((rename Function.Embedding.inl).comp (convergentSeries τ).val).codRestrict _
    fun F ↦ rename_mem_convergentSeries _ F.2

/-- The value `F (0, x)` of a convergent power series `F (T, x)` at the parameter `T = 0`. -/
def centralSeries (τ σ : Type*) : convergentSeries (τ ⊕ σ) →ₐ[ℝ] convergentSeries σ :=
  ((killCompl Function.Embedding.inr).comp (convergentSeries (τ ⊕ σ)).val).codRestrict _
    fun F ↦ killCompl_mem_convergentSeries _ F.2

theorem centralSeries_surjective (τ σ : Type*) :
    Function.Surjective (centralSeries τ σ) := fun F ↦
  ⟨⟨rename Function.Embedding.inr F.1, rename_mem_convergentSeries _ F.2⟩,
    Subtype.ext (killCompl_rename_app F.1)⟩

theorem centralSeries_coordinate (i : σ) :
    centralSeries τ σ (coordinateSeries (.inr i)) = coordinateSeries i :=
  Subtype.ext (killCompl_X (e := Function.Embedding.inr) i)

end Ring

section Division

variable {τ σ : Type*}

theorem eventually_coeffNorm_ne_top {F : MvPowerSeries σ ℝ} (hF : F ∈ convergentSeries σ) :
    ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, coeffNorm (fun d ↦ (r : ℝ≥0∞) ^ d.degree) F ≠ ∞ := by
  obtain ⟨R, hR, h⟩ := mem_convergentSeries.mp hF
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  exact ne_top_of_le_ne_top h (coeffNorm_mono (fun d ↦ by gcongr; exact hr.2.le) F)

/-- A normal variable whose exponent in `d` is at least `N`, if there is one. -/
def largeIndex (N : ℕ) (d : τ ⊕ σ →₀ ℕ) : Option σ :=
  open Classical in if h : ∃ i, N ≤ d (.inr i) then some h.choose else none

theorem le_of_largeIndex_eq {N : ℕ} {d : τ ⊕ σ →₀ ℕ} {i : σ} (h : largeIndex N d = some i) :
    N ≤ d (.inr i) := by
  unfold largeIndex at h
  split_ifs at h with ex
  rw [← Option.some.inj h]
  exact ex.choose_spec

theorem lt_of_largeIndex_eq {N : ℕ} {d : τ ⊕ σ →₀ ℕ} (h : largeIndex N d = none) (i : σ) :
    d (.inr i) < N := by
  unfold largeIndex at h
  split_ifs at h with ex
  exact not_le.mp fun le ↦ ex ⟨i, le⟩

/-- The part of a power series in which all exponents of the normal variables are less than `N`. -/
def lowPart (N : ℕ) (F : MvPowerSeries (τ ⊕ σ) ℝ) : MvPowerSeries (τ ⊕ σ) ℝ :=
  fun d ↦ if largeIndex N d = none then coeff d F else 0

theorem coeff_lowPart (N : ℕ) (F : MvPowerSeries (τ ⊕ σ) ℝ) (d : τ ⊕ σ →₀ ℕ) :
    coeff d (lowPart N F) = if largeIndex N d = none then coeff d F else 0 := rfl

open Classical in
/-- The monomials of a power series that are assigned to the variable `x_i`, divided by
`x_i ^ N`. -/
def divideBy (N : ℕ) (i : σ) : MvPowerSeries (τ ⊕ σ) ℝ →ₗ[ℝ] MvPowerSeries (τ ⊕ σ) ℝ :=
  LinearMap.pi fun d ↦
    if largeIndex N (d + .single (.inr i) N) = some i then coeff (d + .single (.inr i) N) else 0

open Classical in
theorem coeff_divideBy (N : ℕ) (i : σ) (F : MvPowerSeries (τ ⊕ σ) ℝ) (d : τ ⊕ σ →₀ ℕ) :
    coeff d (divideBy N i F) = if largeIndex N (d + .single (.inr i) N) = some i then
      coeff (d + .single (.inr i) N) F else 0 := by
  change (ite (largeIndex N (d + .single (.inr i) N) = some i) (coeff (d + .single (.inr i) N))
    (0 : MvPowerSeries (τ ⊕ σ) ℝ →ₗ[ℝ] ℝ)) F = _
  split_ifs <;> rfl

open Classical in
theorem coeff_pow_mul_divideBy (N : ℕ) (i : σ) (F : MvPowerSeries (τ ⊕ σ) ℝ) (d : τ ⊕ σ →₀ ℕ) :
    coeff d (X (.inr i) ^ N * divideBy N i F) =
      if largeIndex N d = some i then coeff d F else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]
  by_cases le : Finsupp.single (.inr i) N ≤ d
  · rw [ite_eq_left le, coeff_divideBy, tsub_add_cancel_of_le le]
  · rw [ite_eq_right le,
      ite_eq_right fun h ↦ le (Finsupp.single_le_iff.mpr (le_of_largeIndex_eq h))]

/-- Division of a power series by the powers `x_i ^ N` of the normal variables. -/
theorem lowPart_add_sum [Fintype σ] (N : ℕ) (F : MvPowerSeries (τ ⊕ σ) ℝ) :
    lowPart N F + ∑ i, X (.inr i) ^ N * divideBy N i F = F := by
  classical
  ext d
  rw [map_add, map_sum, coeff_lowPart]
  simp only [coeff_pow_mul_divideBy]
  cases largeIndex N d <;> simp

variable [Fintype τ] [Fintype σ]

/-- The weight `t ^ |β| r ^ |γ|` of the monomial `T ^ β x ^ γ`. -/
def splitWeight (t r : ℝ≥0) (d : τ ⊕ σ →₀ ℕ) : ℝ≥0∞ :=
  (t : ℝ≥0∞) ^ (∑ i, d (.inl i)) * (r : ℝ≥0∞) ^ ∑ i, d (.inr i)

theorem splitWeight_add (t r : ℝ≥0) (d e : τ ⊕ σ →₀ ℕ) :
    splitWeight t r (d + e) = splitWeight t r d * splitWeight t r e := by
  simp only [splitWeight, add_apply, sum_add_distrib, pow_add]
  ring

theorem splitWeight_self (r : ℝ≥0) :
    splitWeight r r = fun d : τ ⊕ σ →₀ ℕ ↦ (r : ℝ≥0∞) ^ d.degree := by
  funext d
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, pow_add, splitWeight]

theorem splitWeight_mono {t t' r r' : ℝ≥0} (ht : t ≤ t') (hr : r ≤ r') (d : τ ⊕ σ →₀ ℕ) :
    splitWeight t r d ≤ splitWeight t' r' d := by
  unfold splitWeight
  gcongr

theorem coeffNorm_divideBy_le (t r : ℝ≥0) (N : ℕ) (i : σ) (F : MvPowerSeries (τ ⊕ σ) ℝ) :
    coeffNorm (splitWeight t r) (divideBy N i F) * (r : ℝ≥0∞) ^ N ≤
      coeffNorm (splitWeight t r) F := by
  classical
  rw [coeffNorm, ← ENNReal.tsum_mul_right]
  refine (tsum_le_tsum fun d ↦ ?_).trans (tsum_comp_le_tsum_of_injective
    (add_left_injective (Finsupp.single (.inr i) N)) fun d ↦ ‖coeff d F‖ₑ * splitWeight t r d)
  have weight : splitWeight t r (Finsupp.single (.inr i : τ ⊕ σ) N) = (r : ℝ≥0∞) ^ N := by
    simp [splitWeight, Finsupp.single_apply]
  rw [coeff_divideBy]
  split_ifs
  · rw [splitWeight_add, weight, mul_assoc]
  · simp

/-- If all monomials of `F` contain a parameter, then the norm of `F` tends to zero with the radius
of the parameters. -/
theorem coeffNorm_scale_le {l : ℝ≥0} (hl : l ≤ 1) (r : ℝ≥0) {F : MvPowerSeries (τ ⊕ σ) ℝ}
    (zero : ∀ d : τ ⊕ σ →₀ ℕ, (∀ j, d (.inl j) = 0) → coeff d F = 0) :
    coeffNorm (splitWeight (l * r) r) F ≤ l * coeffNorm (splitWeight r r) F := by
  rw [coeffNorm, coeffNorm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun d ↦ ?_
  by_cases h : ∀ j, d (.inl j) = 0
  · simp [zero d h]
  push Not at h
  obtain ⟨j, hj⟩ := h
  have pos : 1 ≤ ∑ i, d (.inl i) := (Nat.one_le_iff_ne_zero.mpr hj).trans
    (single_le_sum (f := fun i ↦ d (.inl i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
  have le : (l : ℝ≥0∞) ^ (∑ i, d (.inl i)) ≤ l := by
    simpa using pow_le_pow_right_of_le_one (a := (l : ℝ≥0∞)) (by exact_mod_cast hl) pos
  calc _ = (l : ℝ≥0∞) ^ (∑ i, d (.inl i)) * (‖coeff d F‖ₑ * splitWeight r r d) := by
        simp only [splitWeight, ENNReal.coe_mul, mul_pow]
        ring
    _ ≤ _ := by gcongr

/-- **Division with remainder.** If all monomials of the convergent power series `h_i` contain a
parameter, then the equation `G = F + ∑ h_i Q_i G`, where `Q_i` is the division by `x_i ^ N`, has
a convergent solution. -/
theorem exists_division (N : ℕ) {h : σ → MvPowerSeries (τ ⊕ σ) ℝ}
    (conv : ∀ i, h i ∈ convergentSeries (τ ⊕ σ))
    (zero : ∀ i, ∀ d : τ ⊕ σ →₀ ℕ, (∀ j, d (.inl j) = 0) → coeff d (h i) = 0)
    {F : MvPowerSeries (τ ⊕ σ) ℝ} (hF : F ∈ convergentSeries (τ ⊕ σ)) :
    ∃ G ∈ convergentSeries (τ ⊕ σ), G = F + ∑ i, h i * divideBy N i G := by
  obtain ⟨r, ⟨normF, normh⟩, hr⟩ := (((eventually_coeffNorm_ne_top hF).and
    (eventually_all.mpr fun i ↦ eventually_coeffNorm_ne_top (conv i))).and
      self_mem_nhdsWithin).exists
  replace hr : 0 < r := hr
  simp only [← splitWeight_self] at normF normh
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, (S : ℝ≥0∞) = ∑ i, coeffNorm (splitWeight r r) (h i) :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.sum_ne_top.mpr fun i _ ↦ normh i)⟩
  obtain ⟨l, pos, one, small⟩ : ∃ l : ℝ≥0, 0 < l ∧ l ≤ 1 ∧ l * S * (r ^ N)⁻¹ ≤ 2⁻¹ := by
    refine ⟨min 1 (r ^ N / (2 * (1 + S))), by positivity, min_le_left _ _, ?_⟩
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc _ ≤ r ^ N / (2 * (1 + S)) * (1 + S) := by
          gcongr
          exacts [min_le_right _ _, le_add_self]
      _ = _ := by field_simp
  let H : MvPowerSeries (τ ⊕ σ) ℝ →ₗ[ℝ] MvPowerSeries (τ ⊕ σ) ℝ :=
    ∑ i, (LinearMap.mulLeft ℝ (h i)).comp (divideBy N i)
  have apply (G : MvPowerSeries (τ ⊕ σ) ℝ) : H G = ∑ i, h i * divideBy N i G := by
    simp [H, LinearMap.sum_apply]
  have contraction (G : MvPowerSeries (τ ⊕ σ) ℝ) : coeffNorm (splitWeight (l * r) r) (H G) ≤
      2⁻¹ * coeffNorm (splitWeight (l * r) r) G := by
    have quotient (i : σ) : coeffNorm (splitWeight (l * r) r) (divideBy N i G) ≤
        ((r : ℝ≥0∞) ^ N)⁻¹ * coeffNorm (splitWeight (l * r) r) G := by
      rw [mul_comm (_ ^ N)⁻¹, ← div_eq_mul_inv]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (by simp [hr.ne'])) (Or.inl (by simp))).mpr
        (coeffNorm_divideBy_le _ _ _ _ _)
    rw [apply]
    calc _ ≤ ∑ i, coeffNorm (splitWeight (l * r) r) (h i * divideBy N i G) := coeffNorm_sum_le _ _ _
      _ ≤ ∑ i, (l * coeffNorm (splitWeight r r) (h i)) *
          (((r : ℝ≥0∞) ^ N)⁻¹ * coeffNorm (splitWeight (l * r) r) G) :=
        sum_le_sum fun i _ ↦ (coeffNorm_mul_le (splitWeight_add _ _) _ _).trans
          (mul_le_mul' (coeffNorm_scale_le one r (zero i)) (quotient i))
      _ = ((l * S * (r ^ N)⁻¹ : ℝ≥0) : ℝ≥0∞) * coeffNorm (splitWeight (l * r) r) G := by
        rw [← sum_mul, ← mul_sum, ← hS, ← mul_assoc, ENNReal.coe_mul, ENNReal.coe_mul,
          ENNReal.coe_inv (by positivity), ENNReal.coe_pow]
      _ ≤ _ := by
        gcongr
        calc _ ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr small
          _ = 2⁻¹ := by rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  have shrink : l * r ≤ r := mul_le_of_le_one_left (zero_le) one
  obtain ⟨G, normG, eq⟩ := exists_eq_add_of_contraction (W := splitWeight (l * r) r)
    (fun d ↦ by simp [splitWeight, pos.ne', hr.ne']) contraction
    (ne_top_of_le_ne_top normF (coeffNorm_mono (splitWeight_mono shrink le_rfl) F))
  refine ⟨G, mem_convergentSeries.mpr ⟨l * r, by positivity, ?_⟩, by rw [← apply]; exact eq⟩
  rw [← splitWeight_self]
  exact ne_top_of_le_ne_top normG (coeffNorm_mono (splitWeight_mono le_rfl shrink) G)

end Division

section Finite

variable {τ σ : Type*}

/-- The coefficient of `x ^ γ` in a power series, as a power series in the parameters. -/
def normalCoeff (γ : σ →₀ ℕ) (F : MvPowerSeries (τ ⊕ σ) ℝ) : MvPowerSeries τ ℝ :=
  fun β ↦ coeff (Finsupp.sumElim β γ) F

theorem coeff_normalCoeff (γ : σ →₀ ℕ) (F : MvPowerSeries (τ ⊕ σ) ℝ) (β : τ →₀ ℕ) :
    coeff β (normalCoeff γ F) = coeff (Finsupp.sumElim β γ) F := rfl

theorem exists_eq_sumElim (d : τ ⊕ σ →₀ ℕ) : ∃ β γ, d = Finsupp.sumElim β γ :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d).symm⟩

/-- A power series in which only the powers `x ^ γ` with `γ` in a finite set occur is a combination
of these powers with coefficients in the parameters. -/
theorem eq_sum_normalCoeff {F : MvPowerSeries (τ ⊕ σ) ℝ} {s : Finset (σ →₀ ℕ)}
    (hs : ∀ β γ, γ ∉ s → coeff (Finsupp.sumElim β γ) F = 0) :
    F = ∑ γ ∈ s, rename Function.Embedding.inl (normalCoeff γ F) *
      monomial (Finsupp.sumElim 0 γ) 1 := by
  classical
  ext d
  obtain ⟨β, γ, rfl⟩ := exists_eq_sumElim d
  have term (δ : σ →₀ ℕ) : coeff (Finsupp.sumElim β γ)
      (rename Function.Embedding.inl (normalCoeff δ F) * monomial (Finsupp.sumElim 0 δ) 1) =
        if γ = δ then coeff (Finsupp.sumElim β γ) F else 0 := by
    rw [coeff_mul_monomial, mul_one]
    by_cases le : δ ≤ γ
    · obtain ⟨ε, rfl⟩ := exists_add_of_le le
      have sub : Finsupp.sumElim β (δ + ε) = Finsupp.sumElim β ε + Finsupp.sumElim 0 δ := by
        ext (i | i) <;> simp [add_comm]
      rw [sub, ite_eq_left le_add_self, add_tsub_cancel_right]
      by_cases hε : ε = 0
      · subst hε
        have embed : Finsupp.sumElim β (0 : σ →₀ ℕ) =
            Finsupp.embDomain Function.Embedding.inl β := by
          ext (i | i)
          · exact (Finsupp.embDomain_apply_self Function.Embedding.inl β i).symm
          · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
            simp
        rw [ite_eq_left (add_zero δ), embed, coeff_embDomain_rename, coeff_normalCoeff, ← embed,
          ← sub, add_zero]
      · rw [ite_eq_right (by simpa using hε), coeff_rename_eq_zero]
        rintro ⟨x, hx⟩
        refine hε (Finsupp.ext fun i ↦ ?_)
        have := DFunLike.congr_fun hx (.inr i)
        rwa [Finsupp.mapDomain_of_notMem_range _ _ (by simp), eq_comm] at this
    · rw [ite_eq_right fun h ↦ le fun i ↦ by simpa using h (.inr i),
        ite_eq_right fun h ↦ le h.symm.le]
  rw [map_sum, Finset.sum_congr rfl fun δ _ ↦ term δ, Finset.sum_ite_eq]
  split_ifs with h
  exacts [rfl, hs β γ h]

variable [Fintype τ] [Fintype σ]

theorem normalCoeff_mem (γ : σ →₀ ℕ) {F : MvPowerSeries (τ ⊕ σ) ℝ}
    (hF : F ∈ convergentSeries (τ ⊕ σ)) : normalCoeff γ F ∈ convergentSeries τ := by
  rw [mem_convergentSeries] at hF ⊢
  obtain ⟨r, hr, h⟩ := hF
  refine ⟨r, hr, fun top ↦ h (top_le_iff.mp ?_)⟩
  have inj : Function.Injective fun β : τ →₀ ℕ ↦ Finsupp.sumElim β γ := fun β β' eq ↦
    Finsupp.ext fun i ↦ by simpa using DFunLike.congr_fun eq (.inl i)
  calc ∞ = coeffNorm (fun d ↦ (r : ℝ≥0∞) ^ d.degree) (normalCoeff γ F) * (r : ℝ≥0∞) ^ γ.degree := by
        rw [top, ENNReal.top_mul (by simp [hr.ne'])]
    _ = ∑' β, ‖coeff (Finsupp.sumElim β γ) F‖ₑ * (r : ℝ≥0∞) ^ (Finsupp.sumElim β γ).degree := by
        rw [coeffNorm, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun β ↦ ?_
        rw [coeff_normalCoeff, mul_assoc, ← pow_add]
        congr 2
        simp [Finsupp.degree_eq_sum]
    _ ≤ _ := tsum_comp_le_tsum_of_injective inj fun d ↦ ‖coeff d F‖ₑ * (r : ℝ≥0∞) ^ d.degree

omit [Fintype τ] [Fintype σ] in
theorem lowPart_mem (N : ℕ) {F : MvPowerSeries (τ ⊕ σ) ℝ} (hF : F ∈ convergentSeries (τ ⊕ σ)) :
    lowPart N F ∈ convergentSeries (τ ⊕ σ) := by
  rw [mem_convergentSeries] at hF ⊢
  obtain ⟨r, hr, h⟩ := hF
  refine ⟨r, hr, ne_top_of_le_ne_top h (tsum_le_tsum fun d ↦ ?_)⟩
  rw [coeff_lowPart]
  split_ifs <;> simp

theorem divideBy_mem (N : ℕ) (i : σ) {F : MvPowerSeries (τ ⊕ σ) ℝ}
    (hF : F ∈ convergentSeries (τ ⊕ σ)) : divideBy N i F ∈ convergentSeries (τ ⊕ σ) := by
  rw [mem_convergentSeries] at hF ⊢
  obtain ⟨r, hr, h⟩ := hF
  rw [← splitWeight_self] at h
  refine ⟨r, hr, fun top ↦ h (top_le_iff.mp ?_)⟩
  rw [← splitWeight_self] at top
  have := coeffNorm_divideBy_le r r N i F
  rwa [top, ENNReal.top_mul (by simp [hr.ne'])] at this

/-- **Lemma B.1, finiteness.** Let `I` be an ideal of the ring `ℝ{T, x}` of convergent power series
such that a power of the maximal ideal of `ℝ{x}` lies in the image of `I` at `T = 0`. Then
`ℝ{T, x} / I` is a finite `ℝ{T}`-module. -/
theorem finite_quotient_convergentSeries (I : Ideal (convergentSeries (τ ⊕ σ))) {N : ℕ}
    (h : Ideal.span (Set.range (coordinateSeries (σ := σ))) ^ N ≤ I.map (centralSeries τ σ)) :
    ((Ideal.Quotient.mk I).comp (parameterSeries τ σ).toRingHom).Finite := by
  classical
  have lift (i : σ) : ∃ p ∈ I, centralSeries τ σ p = coordinateSeries i ^ N :=
    (Ideal.mem_map_iff_of_surjective _ (centralSeries_surjective τ σ)).mp
      (h (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) N))
  choose p mem value using lift
  let q (i : σ) : convergentSeries (τ ⊕ σ) := coordinateSeries (.inr i) ^ N - p i
  have zero (i : σ) (d : τ ⊕ σ →₀ ℕ) (hd : ∀ j, d (.inl j) = 0) : coeff d (q i).1 = 0 := by
    have central : centralSeries τ σ (q i) = 0 := by
      rw [map_sub, map_pow, centralSeries_coordinate, value, sub_self]
    obtain ⟨β, γ, rfl⟩ := exists_eq_sumElim d
    have embed : Finsupp.sumElim β γ = Finsupp.embDomain Function.Embedding.inr γ := by
      ext (i | i)
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)]
        exact hd i
      · exact (Finsupp.embDomain_apply_self Function.Embedding.inr γ i).symm
    rw [embed, ← coeff_killCompl]
    exact congrArg (fun F : convergentSeries σ ↦ coeff γ F.1) central
  let gen (γ : σ →₀ ℕ) : convergentSeries (τ ⊕ σ) :=
    ⟨monomial (Finsupp.sumElim 0 γ) 1, monomial_mem_convergentSeries _ _⟩
  let box : Finset (σ →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ ↦ N)
  let _ := ((Ideal.Quotient.mk I).comp (parameterSeries τ σ).toRingHom).toAlgebra
  change Module.Finite (convergentSeries τ) (convergentSeries (τ ⊕ σ) ⧸ I)
  refine ⟨⟨box.image fun γ ↦ Ideal.Quotient.mk I (gen γ), eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨G, hG, eq⟩ := exists_division N (fun i ↦ (q i).2) zero F.2
  let low : convergentSeries (τ ⊕ σ) := ⟨lowPart N G, lowPart_mem N hG⟩
  let quotient (i : σ) : convergentSeries (τ ⊕ σ) := ⟨divideBy N i G, divideBy_mem N i hG⟩
  have split : F = low + ∑ i, p i * quotient i := by
    have total : low + ∑ i, coordinateSeries (.inr i) ^ N * quotient i = ⟨G, hG⟩ :=
      Subtype.ext (by simpa [low, quotient, coordinateSeries] using lowPart_add_sum N G)
    have equation : ⟨G, hG⟩ = F + ∑ i, q i * quotient i :=
      Subtype.ext (by simpa [quotient] using eq)
    simp only [q, sub_mul, sum_sub_distrib] at equation
    rw [← total] at equation
    linear_combination -equation
  have sum : low = ∑ γ ∈ box, parameterSeries τ σ
      ⟨normalCoeff γ low.1, normalCoeff_mem γ low.2⟩ * gen γ := by
    refine Subtype.ext ((eq_sum_normalCoeff (s := box) fun β γ hγ ↦ ?_).trans ?_)
    · rw [coeff_lowPart, ite_eq_right]
      refine fun none ↦ hγ (Finset.mem_Iic.mpr fun i ↦ ?_)
      simpa using (lt_of_largeIndex_eq none i).le
    · exact (map_sum (convergentSeries (τ ⊕ σ)).val (fun γ ↦ parameterSeries τ σ
        ⟨normalCoeff γ low.1, normalCoeff_mem γ low.2⟩ * gen γ) box).symm
  have mem_ideal : ∑ i, p i * quotient i ∈ I :=
    sum_mem fun i _ ↦ I.mul_mem_right _ (mem i)
  rw [split, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr mem_ideal, add_zero, sum, map_sum]
  refine sum_mem fun γ hγ ↦ ?_
  rw [map_mul]
  exact Submodule.smul_mem _ (⟨normalCoeff γ low.1, normalCoeff_mem γ low.2⟩ : convergentSeries τ)
    (Submodule.subset_span (Finset.mem_coe.mpr (mem_image_of_mem _ hγ)))

/-- **Lemma B.1 for convergent power series.** Let `g` be a family of convergent power series in the
parameters `T` and the normal variables `x`, and suppose that a power of the maximal ideal of `ℝ{x}`
lies in the ideal generated by the series `g_j (0, x)`. Then `ℝ{T, x} / (g)` is a finite
`ℝ{T}`-module, and for every normal variable `x_i` the ideal `(g)` contains a monic polynomial in
`x_i` of positive degree with coefficients in `ℝ{T}`. -/
theorem analytic_coordinate_monics {ι : Type*} (g : ι → convergentSeries (τ ⊕ σ)) {N : ℕ}
    (h : Ideal.span (Set.range (coordinateSeries (σ := σ))) ^ N ≤
      Ideal.span (Set.range fun j ↦ centralSeries τ σ (g j))) :
    ((Ideal.Quotient.mk (Ideal.span (Set.range g))).comp (parameterSeries τ σ).toRingHom).Finite ∧
      ∀ i : σ, ∃ P : Polynomial (convergentSeries τ), P.Monic ∧ 0 < P.natDegree ∧
        P.eval₂ (parameterSeries τ σ).toRingHom (coordinateSeries (.inr i)) ∈
          Ideal.span (Set.range g) := by
  have finite := finite_quotient_convergentSeries (Ideal.span (Set.range g)) (N := N)
    (by rwa [Ideal.map_span, ← Set.range_comp])
  refine ⟨finite, fun i ↦ ?_⟩
  obtain ⟨p, monic, root⟩ := finite.to_isIntegral
    (Ideal.Quotient.mk (Ideal.span (Set.range g)) (coordinateSeries (.inr i)))
  refine ⟨p * .X, monic.mul Polynomial.monic_X, ?_, ?_⟩
  · rw [monic.natDegree_mul Polynomial.monic_X, Polynomial.natDegree_X]
    exact Nat.succ_pos _
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
    refine Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [Polynomial.hom_eval₂]
    exact root

end Finite

end Resolution
