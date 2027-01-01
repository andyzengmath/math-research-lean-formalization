module

public import EndpointMatrices.Borel
public import SmoothKernels.InfiniteOrder

/-!
# Borel's lemma with parameters and common support

Let `P` be a real normed space, `K` a compact subset of `P`, and let `a 0, a 1, …` be smooth
functions on `P` with support in `K`. For every neighbourhood `U` of `0` on the line there is a
smooth function `F(y, z)` on `ℝ × P` with compact support in `U × K` such that
`(∂/∂y)ʲ F(0, z) / j! = a j z` for all `j` and `z` (`exists_contDiff_taylor_eq`).

This is Lemma A.3 of the paper *Negative algebraic K-theory of smooth kernel algebras*, label
`lem:common-support-borel`, where `P = ℝᵐ`. As in the paper, `F` is the sum of a series with the
terms `g j y * a j z`, where `g j` is a smooth function on the line with compact support and with
the Taylor series `y ^ j` at `0`. The functions `g j` are chosen so that the series converges with
all its derivatives. Here the sum is multiplied by a cutoff function of `y`, so that its support
lies in `U × K`. In the paper this is achieved by the choice of the functions `g j`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Nat

namespace KernelJets

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivatives in the first variable of a smooth function on `ℝ × P` are the values of its
iterated derivatives on the vector `(1, 0)`. -/
theorem iteratedDeriv_prodMk_left {F : ℝ × P → ℂ} (hF : ContDiff ℝ ∞ F) (j : ℕ) (y : ℝ) (z : P) :
    iteratedDeriv j (fun y ↦ F (y, z)) y = iteratedFDeriv ℝ j F (y, z) fun _ ↦ (1, 0) := by
  have h₁ : (fun y ↦ F (y, z)) =
      (fun q : ℝ × P ↦ F (q + (0, z))) ∘ ContinuousLinearMap.inl ℝ ℝ P := by
    funext y
    simp
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × P ↦ F (q + (0, z)) := hF.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv, h₁,
    (ContinuousLinearMap.inl ℝ ℝ P).iteratedFDeriv_comp_right h₂ y (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

/-- The terms of the series in the proof of Borel's lemma with parameters. The function `u(y, z)` is
zero where `a z = 0`. At `y = 0` its derivative of order `k` with respect to `y` is `a z`, and the
derivatives of all other orders with respect to `y` are zero. All derivatives of `u` are bounded,
and the norms of those of order less than `k` are at most `2⁻ᵏ`. In the proof of Borel's lemma `a`
is `k!` times the given Taylor coefficient of index `k`. -/
theorem exists_borel_term_parameters (k : ℕ) {a : P → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) : ∃ u : ℝ × P → ℂ, ContDiff ℝ ∞ u ∧
      (∀ j z, iteratedDeriv j (fun y ↦ u (y, z)) 0 = if j = k then a z else 0) ∧
      (∀ y z, a z = 0 → u (y, z) = 0) ∧ (∀ j, ∃ C, ∀ q, ‖iteratedFDeriv ℝ j u q‖ ≤ C) ∧
      ∀ j < k, ∀ q, ‖iteratedFDeriv ℝ j u q‖ ≤ (1 / 2) ^ k := by
  obtain ⟨η, hη, hηc, hη₀⟩ := EndpointMatrices.exists_contDiff_hasCompactSupport_iteratedDeriv k
  let g (q : ℝ × P) : ℂ := η q.1 • a q.2
  have hg : ContDiff ℝ ∞ g := (hη.comp contDiff_fst).smul (ha.comp contDiff_snd)
  have hgc : HasCompactSupport g := by
    refine .intro (hηc.isCompact.prod hac.isCompact) fun q hq ↦ ?_
    by_cases h : q.1 ∈ tsupport η
    · have h₁ : a q.2 = 0 := image_eq_zero_of_notMem_tsupport fun h₂ ↦ hq ⟨h, h₂⟩
      change η q.1 • a q.2 = 0
      rw [h₁, smul_zero]
    · change η q.1 • a q.2 = 0
      rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
  obtain ⟨M, hM₀, hM⟩ := hgc.exists_bound_iteratedFDeriv hg k
  set t : ℝ := max 1 (2 ^ k * M)
  have ht₁ : 1 ≤ t := le_max_left _ _
  have ht₀ : 0 < t := one_pos.trans_le ht₁
  -- the map `(y, z) ↦ (t y, z)`
  let L : ℝ × P →L[ℝ] ℝ × P :=
    (t • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ P)
  have hL : ‖L‖ ≤ t := by
    refine L.opNorm_le_bound ht₀.le fun q ↦ ?_
    change max ‖t * q.1‖ ‖q.2‖ ≤ t * max ‖q.1‖ ‖q.2‖
    rw [norm_mul, Real.norm_of_nonneg ht₀.le]
    refine max_le (by gcongr; exact le_max_left _ _) ?_
    exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) ht₁)
  let u (q : ℝ × P) : ℂ := (t ^ k)⁻¹ • g (L q)
  have hu : ContDiff ℝ ∞ u := (hg.comp L.contDiff).const_smul _
  have hnorm {j : ℕ} {B : ℝ} (hB : ∀ q, ‖iteratedFDeriv ℝ j g q‖ ≤ B) (q : ℝ × P) :
      ‖iteratedFDeriv ℝ j u q‖ ≤ (t ^ k)⁻¹ * (B * t ^ j) := by
    have h₁ : iteratedFDeriv ℝ j u q = (t ^ k)⁻¹ • iteratedFDeriv ℝ j (g ∘ L) q :=
      iteratedFDeriv_const_smul_apply' ((hg.comp L.contDiff).contDiffAt.of_le
        (by exact_mod_cast le_top))
    rw [h₁, L.iteratedFDeriv_comp_right hg q (by exact_mod_cast le_top), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    · exact (norm_nonneg _).trans (hB q)
    · exact hB _
  refine ⟨u, hu, fun j z ↦ ?_, fun y z hz ↦ ?_, fun j ↦ ?_, fun j hj q ↦ ?_⟩
  · have h₁ : (fun y ↦ u (y, z)) = fun y ↦ ((t ^ k)⁻¹ * η (t * y)) • a z := by
      funext y
      change (t ^ k)⁻¹ • η (t * y) • a z = _
      rw [smul_smul]
    have h₂ : ContDiff ℝ ∞ fun y ↦ (t ^ k)⁻¹ * η (t * y) :=
      contDiff_const.mul (hη.comp (contDiff_const.mul contDiff_id))
    rw [h₁, iteratedDeriv_smul_const (h₂.contDiffAt.of_le (mod_cast le_top)),
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (hη.of_le (mod_cast le_top))]
    beta_reduce
    rw [mul_zero, hη₀]
    split_ifs with h
    · rw [h, mul_one, inv_mul_cancel₀ (pow_pos ht₀ k).ne', one_smul]
    · rw [mul_zero, mul_zero, zero_smul]
  · change (t ^ k)⁻¹ • η (t * y) • a z = 0
    rw [hz, smul_zero, smul_zero]
  · obtain ⟨C, -, hC⟩ := hgc.exists_bound_iteratedFDeriv hg j
    exact ⟨_, hnorm (hC j le_rfl)⟩
  · refine (hnorm (hM j hj.le) q).trans ?_
    have h₁ : (t ^ k)⁻¹ * t ^ j ≤ t⁻¹ := by
      rw [inv_mul_le_iff₀ (pow_pos ht₀ k), ← div_eq_mul_inv, le_div_iff₀ ht₀, ← pow_succ]
      exact pow_le_pow_right₀ ht₁ hj
    calc (t ^ k)⁻¹ * (M * t ^ j) = (t ^ k)⁻¹ * t ^ j * M := by ring
      _ ≤ t⁻¹ * M := by gcongr
      _ ≤ (1 / 2) ^ k := by
        rw [inv_mul_le_iff₀ ht₀, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          mul_comm]
        exact le_max_right _ _

/-- **Lemma A.3**, Borel's lemma with parameters and common support. Let `K` be a compact subset of
a real normed space `P`, for example of `ℝᵐ`, and let `a 0, a 1, …` be smooth functions on `P` with
support in `K`. For every neighbourhood `U` of `0` in `ℝ` there is a smooth function `F` on `ℝ × P`
with compact support contained in `U ×ˢ K` whose Taylor coefficients
`(∂/∂y)ʲ F(0, z) / j!` are the given functions `a j z`.

The support in `z` is controlled by the same set `K` for all coefficients. So for a family of such
sequences with a common set `K`, all the functions `F` have their support in `U ×ˢ K`. -/
theorem exists_contDiff_taylor_eq {K : Set P} (hK : IsCompact K) {U : Set ℝ} (hU : U ∈ 𝓝 0)
    {a : ℕ → P → ℂ} (ha : ∀ j, ContDiff ℝ ∞ (a j)) (haK : ∀ j, tsupport (a j) ⊆ K) :
    ∃ F : ℝ × P → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ×ˢ K ∧
      ∀ j z, iteratedDeriv j (fun y ↦ F (y, z)) 0 / j ! = a j z := by
  have hac (j : ℕ) : HasCompactSupport (a j) := hK.of_isClosed_subset (isClosed_tsupport _) (haK j)
  have hf (j : ℕ) : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  choose u hu hu₀ hua hC hsmall using fun k ↦ exists_borel_term_parameters k
    (a := fun z ↦ (k ! : ℂ) * a k z) (contDiff_const.mul (ha k)) (hac k).mul_left
  choose C hC using hC
  let v (j k : ℕ) : ℝ := (1 / 2) ^ k + if k ≤ j then C k j else 0
  have hv (j : ℕ) : Summable (v j) := by
    refine summable_geometric_two.add (summable_of_ne_finset_zero (s := Finset.range (j + 1)) ?_)
    intro k hk
    exact ite_eq_right fun h ↦ hk (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have huv (j k : ℕ) (q : ℝ × P) : ‖iteratedFDeriv ℝ j (u k) q‖ ≤ v j k := by
    by_cases h : k ≤ j
    · simp only [v, ite_eq_left h]
      exact (hC k j q).trans (le_add_of_nonneg_left (by positivity))
    · simp only [v, ite_eq_right h, add_zero]
      exact hsmall k j (not_le.1 h) q
  let G (q : ℝ × P) : ℂ := ∑' k, u k q
  have hG : ContDiff ℝ ∞ G :=
    contDiff_tsum (N := ⊤) hu (fun j _ ↦ hv j) fun j k q _ ↦ huv j k q
  have hGz {z : P} (hz : z ∉ K) (y : ℝ) : G (y, z) = 0 := by
    have h (k : ℕ) : u k (y, z) = 0 := hua k y z (by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (haK k h), mul_zero])
    change ∑' k, u k (y, z) = 0
    simp only [h, tsum_zero]
  have hG₀ (j : ℕ) (z : P) : iteratedDeriv j (fun y ↦ G (y, z)) 0 = j ! * a j z := by
    have h₁ : Summable fun k ↦ iteratedFDeriv ℝ j (u k) ((0 : ℝ), z) :=
      .of_norm_bounded (hv j) fun k ↦ huv j k _
    rw [iteratedDeriv_prodMk_left hG, iteratedFDeriv_tsum_apply (N := ⊤) hu (fun j _ ↦ hv j)
      (fun j k q _ ↦ huv j k q) le_top, tsum_apply h₁]
    simp only [← iteratedDeriv_prodMk_left (hu _), hu₀]
    rw [tsum_eq_single j fun k hk ↦ ite_eq_right hk.symm, ite_eq_left rfl]
  -- the cutoff in the variable `y`
  obtain ⟨r, hr₀, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr₀, half_lt_self hr₀⟩
  have hF : tsupport (fun q : ℝ × P ↦ χ q.1 • G q) ⊆ Metric.closedBall 0 r ×ˢ K := by
    refine closure_minimal (fun q hq ↦ ?_) (Metric.isClosed_closedBall.prod hK.isClosed)
    have h₁ : χ q.1 • G q ≠ 0 := hq
    refine ⟨Metric.ball_subset_closedBall (χ.support_eq ▸ left_ne_zero_of_smul h₁), ?_⟩
    by_contra hz
    exact right_ne_zero_of_smul h₁ (hGz hz q.1)
  refine ⟨fun q ↦ χ q.1 • G q, (χ.contDiff.comp contDiff_fst).smul hG,
    ((isCompact_closedBall _ _).prod hK).of_isClosed_subset (isClosed_tsupport _) hF,
    hF.trans (prod_mono_left hr), fun j z ↦ ?_⟩
  have h : (fun y ↦ χ y • G (y, z)) =ᶠ[𝓝 0] fun y ↦ G (y, z) := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  rw [h.iteratedDeriv_eq, hG₀, mul_div_cancel_left₀ _ (hf j)]

end KernelJets
