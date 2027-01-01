module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import SmoothKernels.Criterion
public import SmoothKernels.Division

/-!
# Smooth kernels on the line

This file defines the algebra `lineKernels = C_c^∞(ℝ × ℝ)` of smooth kernels with compact support on
the line, with the product `(K L)(u, v) = ∫ K(u, w) L(w, v) dw`. In the paper *Negative algebraic
K-theory of smooth kernel algebras* it is denoted by `𝓑`. There the kernels are half-densities, and
Lebesgue measure identifies them with functions.

The file proves Theorem 3.3 of the paper for `𝓑`: it is H-unital (`isHUnital_lineKernels`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace SmoothKernels

section Product

/-- The integral of a smooth function `f h w` with respect to `w` is smooth in `h` if `f h w = 0`
for `|w| > R`, with the same `R` for all `h`. -/
theorem contDiff_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : H → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) {R : ℝ} (hR : ∀ h w, R < |w| → f h w = 0) :
    ContDiff ℝ ∞ fun h ↦ ∫ w, f h w := by
  have h₁ (h : H) : ∫ w, f h w = ∫ w in Icc (-R) R, f h w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦
      hR h w (not_le.1 fun h ↦ hw (abs_le.1 h))).symm
  simp only [h₁]
  exact hf.parametric_integral isCompact_Icc subset_rfl measure_Icc_lt_top.ne

/-- A continuous function on the line with bounded support is integrable. -/
theorem integrable_of_bounded_support {f : ℝ → ℂ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ w, R < |w| → f w = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.intro (isCompact_Icc (a := -R) (b := R)) fun w hw ↦
    hR w (not_le.1 fun h ↦ hw (abs_le.1 h)))

/-- The associativity of the product of kernels. Here `K` and `M` are the functions of one variable
which are obtained from the two outer kernels. -/
theorem integral_mul_integral_mul {K M : ℝ → ℂ} {L : ℝ → ℝ → ℂ} (hK : Continuous K)
    (hL : Continuous (Function.uncurry L)) (hM : Continuous M) {R : ℝ}
    (hKR : ∀ w, R < |w| → K w = 0) (hMR : ∀ w, R < |w| → M w = 0) :
    ∫ z, (∫ w, K w * L w z) * M z = ∫ w, K w * ∫ z, L w z * M z := by
  have h : Integrable (Function.uncurry fun z w ↦ K w * L w z * M z) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.intro
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) ?_)
    · exact ((hK.comp continuous_snd).mul (hL.comp continuous_swap)).mul (hM.comp continuous_fst)
    · rintro ⟨z, w⟩ hzw
      change K w * L w z * M z = 0
      by_cases hz : |z| ≤ R
      · rw [hKR w (not_le.1 fun hw ↦ hzw ⟨abs_le.1 hz, abs_le.1 hw⟩), zero_mul, zero_mul]
      · rw [hMR z (not_le.1 hz), mul_zero]
  calc ∫ z, (∫ w, K w * L w z) * M z = ∫ z, ∫ w, K w * L w z * M z :=
        integral_congr_ae (.of_forall fun z ↦ (integral_mul_const _ _).symm)
    _ = ∫ w, ∫ z, K w * L w z * M z := integral_integral_swap h
    _ = ∫ w, K w * ∫ z, L w z * M z := by
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [mul_assoc, integral_const_mul]

theorem integral_smul_algebra {k : Type*} [CommRing k] [Algebra k ℂ] (c : k) (f : ℝ → ℂ) :
    ∫ w, c • f w = c • ∫ w, f w := by
  simp only [Algebra.smul_def, integral_const_mul]

end Product

/-- The space `C_c^∞(ℝ × ℝ)` of smooth complex functions with compact support on the plane. With the
product `(K L)(u, v) = ∫ K(u, w) L(w, v) dw` it is an algebra without unit. -/
def lineKernels : Submodule ℂ (ℝ × ℝ → ℂ) where
  carrier := {K | ContDiff ℝ ∞ K ∧ HasCompactSupport K}
  add_mem' hK hL := ⟨hK.1.add hL.1, hK.2.add hL.2⟩
  zero_mem' := ⟨contDiff_const, .zero⟩
  smul_mem' c _ hK := ⟨hK.1.const_smul c, hK.2.smul_left⟩

theorem mem_lineKernels {K : ℝ × ℝ → ℂ} :
    K ∈ lineKernels ↔ ContDiff ℝ ∞ K ∧ HasCompactSupport K := .rfl

/-- A function on the plane has compact support if and only if it vanishes outside a square. -/
theorem hasCompactSupport_iff {K : ℝ × ℝ → ℂ} :
    HasCompactSupport K ↔ ∃ R : ℝ, ∀ u v, R < |u| ∨ R < |v| → K (u, v) = 0 := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨R, fun u v huv ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_⟩
    have h₁ : max |u| |v| ≤ R := by simpa [Prod.norm_def] using hR h
    exact huv.elim (((le_max_left _ _).trans h₁).not_gt) (((le_max_right _ _).trans h₁).not_gt)
  · rintro ⟨R, hR⟩
    refine .intro ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))
      fun p hp ↦ hR p.1 p.2 ?_
    by_cases h : |p.1| ≤ R
    · exact .inr (not_le.1 fun h₂ ↦ hp ⟨abs_le.1 h, abs_le.1 h₂⟩)
    · exact .inl (not_le.1 h)

namespace lineKernels

variable (K L M : lineKernels)

theorem exists_bound : ∃ R : ℝ, ∀ u v, R < |u| ∨ R < |v| → K.1 (u, v) = 0 :=
  hasCompactSupport_iff.1 K.2.2

theorem integrable_mul (u v : ℝ) : Integrable fun w ↦ K.1 (u, w) * L.1 (w, v) := by
  obtain ⟨R, hR⟩ := exists_bound K
  refine integrable_of_bounded_support (R := R) ?_ fun w hw ↦ by rw [hR u w (.inr hw), zero_mul]
  exact (K.2.1.continuous.comp (continuous_const.prodMk continuous_id)).mul
    (L.2.1.continuous.comp (continuous_id.prodMk continuous_const))

/-- The product `(K L)(u, v) = ∫ K(u, w) L(w, v) dw`. -/
noncomputable instance : Mul lineKernels where
  mul K L := ⟨fun p ↦ ∫ w, K.1 (p.1, w) * L.1 (w, p.2), by
    obtain ⟨R, hR⟩ := exists_bound K
    obtain ⟨S, hS⟩ := exists_bound L
    refine ⟨contDiff_integral (R := R) ?_ fun p w hw ↦ by rw [hR _ _ (.inr hw), zero_mul],
      hasCompactSupport_iff.2 ⟨max R S, fun u v huv ↦ ?_⟩⟩
    · exact (K.2.1.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).mul
        (L.2.1.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    · refine integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)
      change K.1 (u, w) * L.1 (w, v) = 0
      rcases huv with h | h
      · rw [hR u w (.inl ((le_max_left _ _).trans_lt h)), zero_mul]
      · rw [hS w v (.inr ((le_max_right _ _).trans_lt h)), mul_zero]⟩

theorem mul_apply (u v : ℝ) : (K * L).1 (u, v) = ∫ w, K.1 (u, w) * L.1 (w, v) := rfl

/-- The smooth kernels on the line form an algebra without unit. -/
noncomputable instance : NonUnitalRing lineKernels :=
  { (inferInstance : AddCommGroup lineKernels) with
    mul := (· * ·)
    left_distrib := fun K L M ↦ Subtype.ext <| funext fun p ↦ by
      refine Eq.trans ?_ (integral_add (integrable_mul K L p.1 p.2) (integrable_mul K M p.1 p.2))
      exact integral_congr_ae (.of_forall fun w ↦ mul_add _ _ _)
    right_distrib := fun K L M ↦ Subtype.ext <| funext fun p ↦ by
      refine Eq.trans ?_ (integral_add (integrable_mul K M p.1 p.2) (integrable_mul L M p.1 p.2))
      exact integral_congr_ae (.of_forall fun w ↦ add_mul _ _ _)
    zero_mul := fun K ↦ Subtype.ext <| funext fun p ↦
      integral_eq_zero_of_ae (.of_forall fun w ↦ zero_mul _)
    mul_zero := fun K ↦ Subtype.ext <| funext fun p ↦
      integral_eq_zero_of_ae (.of_forall fun w ↦ mul_zero _)
    mul_assoc := fun K L M ↦ Subtype.ext <| funext fun p ↦ by
      obtain ⟨R, hR⟩ := exists_bound K
      obtain ⟨S, hS⟩ := exists_bound M
      exact integral_mul_integral_mul (R := max R S)
        (K.2.1.continuous.comp (continuous_const.prodMk continuous_id)) L.2.1.continuous
        (M.2.1.continuous.comp (continuous_id.prodMk continuous_const))
        (fun w hw ↦ hR _ _ (.inr ((le_max_left _ _).trans_lt hw)))
        fun w hw ↦ hS _ _ (.inl ((le_max_right _ _).trans_lt hw)) }

variable {k : Type*} [CommRing k] [Algebra k ℂ]

instance : IsScalarTower k lineKernels lineKernels := ⟨fun c K L ↦ Subtype.ext <| funext fun p ↦ by
  refine Eq.trans ?_ (integral_smul_algebra c _)
  exact integral_congr_ae (.of_forall fun w ↦ smul_mul_assoc _ _ _)⟩

instance : SMulCommClass k lineKernels lineKernels := ⟨fun c K L ↦ Subtype.ext <| funext fun p ↦ by
  refine Eq.trans (integral_smul_algebra c _).symm ?_
  exact integral_congr_ae (.of_forall fun w ↦ (mul_smul_comm _ _ _).symm)⟩

/-- If `K(u, w) = 0` for all `w`, or `L(w, v) = 0` for all `w`, then `(K L)(u, v) = 0`. -/
theorem mul_apply_eq_zero {K L : lineKernels} {u v : ℝ}
    (h : (∀ w, K.1 (u, w) = 0) ∨ ∀ w, L.1 (w, v) = 0) : (K * L).1 (u, v) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)
  change K.1 (u, w) * L.1 (w, v) = 0
  rcases h with h | h
  · rw [h w, zero_mul]
  · rw [h w, mul_zero]

/-- **Division of kernels.** Let `K i` be countably many kernels which vanish outside
`[-a, a] × [-a, a]`. There are a kernel `x` and, for every `i`, a kernel `y i` which vanishes
outside this square, such that `x (y i) = K i`. Moreover, a kernel `z` with `z(u, v) = 0` for
`|u| > a` is zero if `x z = 0`. -/
theorem exists_left_division {ι : Type*} [Countable ι] {a : ℝ} (K : ι → lineKernels)
    (hK : ∀ i u v, a < |u| ∨ a < |v| → (K i).1 (u, v) = 0) :
    ∃ (x : lineKernels) (y : ι → lineKernels), (∀ i, x * y i = K i) ∧
      (∀ i u v, a < |u| ∨ a < |v| → (y i).1 (u, v) = 0) ∧
      ∀ z : lineKernels, (∀ u v, a < |u| → z.1 (u, v) = 0) → x * z = 0 → z = 0 := by
  obtain ⟨x, c, hx, hxc, hY, hxY, hinj⟩ := exists_kernel_division (P := ℝ) (F := fun i ↦ (K i).1)
    (fun i ↦ (K i).2.1) fun i u v hu ↦ hK i u v (.inl hu)
  have hy (i : ι) (u v : ℝ) (huv : a < |u| ∨ a < |v|) :
      evenOp c (fun u ↦ (K i).1 (u, v)) u = 0 := by
    rcases huv with hu | hv
    · exact evenOp_eq_zero c (fun u hu ↦ hK i u v (.inl hu)) hu
    · have h : (fun u ↦ (K i).1 (u, v)) = 0 := funext fun u ↦ hK i u v (.inr hv)
      rw [h, evenOp_zero, Pi.zero_apply]
  refine ⟨⟨x, hx, hxc⟩, fun i ↦ ⟨fun q ↦ evenOp c (fun u ↦ (K i).1 (u, q.2)) q.1, hY i,
    hasCompactSupport_iff.2 ⟨a, hy i⟩⟩, fun i ↦ Subtype.ext (funext fun p ↦ hxY i p.1 p.2), hy,
    fun z hz h ↦ Subtype.ext (funext fun p ↦ ?_)⟩
  exact congrFun (hinj (fun w ↦ z.1 (w, p.2))
    (z.2.1.continuous.comp (continuous_id.prodMk continuous_const)) (fun u hu ↦ hz u p.2 hu)
    fun u ↦ congrFun (congrArg Subtype.val h) (u, p.2)) p.1

end lineKernels

/-- **Theorem 3.3** for the algebra `𝓑 = C_c^∞(ℝ × ℝ)`: it is H-unital over every field `k ⊆ ℂ`, for
example over `ℚ`. -/
theorem isHUnital_lineKernels {k : Type*} [Field k] [Algebra k ℂ] :
    HUnital.IsHUnital k lineKernels := by
  refine isHUnital_of_leftFactor_ideal fun s ↦ ?_
  choose R hR using lineKernels.exists_bound
  -- a common bound for the supports, and the division
  let a : ℝ := ∑ K ∈ s, |R K|
  have ha {K : lineKernels} (hK : K ∈ s) : R K ≤ a :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun K ↦ |R K|) (fun _ _ ↦ abs_nonneg _) hK)
  obtain ⟨x, y, hxy, hy, hinj⟩ := lineKernels.exists_left_division (a := a) (fun K : s ↦ K.1)
    fun K u v huv ↦ hR K.1 u v (huv.imp (ha K.2).trans_lt (ha K.2).trans_lt)
  -- the right ideal of the kernels which vanish for `|u| > a`
  let W : Submodule k lineKernels :=
    { carrier := {K | ∀ u v, a < |u| → K.1 (u, v) = 0}
      add_mem' := fun hK hL u v hu ↦
        (congrArg₂ (· + ·) (hK u v hu) (hL u v hu)).trans (add_zero _)
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun c _ hK u v hu ↦ (congrArg (c • ·) (hK u v hu)).trans (smul_zero _) }
  exact ⟨x, W, fun z hz d u v hu ↦ lineKernels.mul_apply_eq_zero (.inl fun w ↦ hz u w hu), hinj,
    fun K hK ↦ ⟨y ⟨K, hK⟩, fun u v hu ↦ hy ⟨K, hK⟩ u v (.inl hu), hxy ⟨K, hK⟩⟩⟩

end SmoothKernels
