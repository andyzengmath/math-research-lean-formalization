module

public import SmoothKernels.KernelFamilies

/-!
# Flat families of kernels

Let `B` be a real normed space of finite dimension and `Γ` a subgroup. For a subset `C` of `B ⧸ Γ`
let `flatKernels Γ C` be the set of the families of kernels in `kernelFamilies Γ` which vanish with
all their derivatives in the variables `(x, u, v)` at the points with `x ∈ C`. The derivatives are
those of the function on `B × ℝ × ℝ` which is periodic with respect to `Γ`. This set is a two-sided
ideal. For the circle `S¹` and a closed set `T` the paper *Negative algebraic K-theory of smooth
kernel algebras* denotes the algebra of families by `𝓓`, the ideal by `𝓙_T` and the quotient by
`𝓓_T`.

The file proves Theorem 3.3 of the paper for these algebras: if `C` is closed, then the ideal, the
algebra of families and the quotient are H-unital (`isHUnital_flatKernels`,
`isHUnital_kernelFamilies`, `isHUnital_kernelFamilies_quotient`).
-/

@[expose] public section

open HUnital MeasureTheory Set
open scoped ContDiff

namespace SmoothKernels

universe u

/-- A smooth function which is flat on `A` is flat on the closure of `A`. -/
theorem isFlatOn_closure {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → G} {A : Set X} (hf : ContDiff ℝ ∞ f)
    (hfA : IsFlatOn f A) : IsFlatOn f (closure A) := fun j ↦
  closure_minimal (t := iteratedFDeriv ℝ j f ⁻¹' {0}) (hfA j) (isClosed_singleton.preimage
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)))

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {Γ : AddSubgroup B}

open kernelFamilies

theorem isFlatOn_baseMul {C : Set (B ⧸ Γ)} {ρ : B ⧸ Γ → ℂ} (hρ : ContDiff ℝ ∞ fun b : B ↦ ρ b)
    (hρC : IsFlatOn (fun b : B ↦ ρ b) {b : B | (b : B ⧸ Γ) ∈ C}) (K : kernelFamilies Γ) :
    IsFlatOn (fun p : B × ℝ × ℝ ↦ (baseMul ρ hρ K).1 (p.1, p.2))
      ({b : B | (b : B ⧸ Γ) ∈ C} ×ˢ univ) := by
  have h₁ := ((hρC.comp_clm hρ (ContinuousLinearMap.fst ℝ B (ℝ × ℝ))).mono
    (A' := {b : B | (b : B ⧸ Γ) ∈ C} ×ˢ univ) fun p hp ↦ hp.1).mul_left
      (hρ.comp contDiff_fst) K.2.1
  have h₂ : (fun p : B × ℝ × ℝ ↦ (baseMul ρ hρ K).1 (p.1, p.2)) =
      fun p ↦ K.1 (p.1, p.2) * ρ p.1 := funext fun p ↦ mul_comm _ _
  rw [h₂]
  exact h₁

/-- A flat family of kernels is the product of a flat function on `B ⧸ Γ` with a family of
kernels. -/
theorem exists_eq_baseMul [FiniteDimensional ℝ B] {C : Set (B ⧸ Γ)} {K : kernelFamilies Γ}
    (hK : IsFlatOn (fun p : B × ℝ × ℝ ↦ K.1 (p.1, p.2)) ({b : B | (b : B ⧸ Γ) ∈ C} ×ˢ univ)) :
    ∃ (ρ : B ⧸ Γ → ℂ) (hρ : ContDiff ℝ ∞ fun b : B ↦ ρ b),
      IsFlatOn (fun b : B ↦ ρ b) {b : B | (b : B ⧸ Γ) ∈ C} ∧
        ∃ L : kernelFamilies Γ, K = baseMul ρ hρ L := by
  have h₁ : {b : B | (b : B ⧸ Γ) ∈ closure C} = closure {b : B | (b : B ⧸ Γ) ∈ C} :=
    QuotientAddGroup.isOpenMap_coe.preimage_closure_eq_closure_preimage
      QuotientAddGroup.continuous_mk C
  have h₂ : IsFlatOn (fun p : B × ℝ × ℝ ↦ K.1 (p.1, p.2))
      ({b : B | (b : B ⧸ Γ) ∈ closure C} ×ˢ univ) := by
    have h₃ := isFlatOn_closure K.2.1 hK
    rwa [closure_prod_eq, closure_univ, ← h₁] at h₃
  obtain ⟨ρ, hρ, -, hρC, hρf, h⟩ := exists_flat_divisor_quotient (P := ℝ × ℝ) Γ
    (isClosed_closure (s := C)) (F := fun _ : Unit ↦ K.1) (fun _ ↦ K.2.1) fun _ ↦ h₂
  obtain ⟨R, hR⟩ := K.2.2
  refine ⟨fun x ↦ (ρ x : ℂ), Complex.ofRealCLM.contDiff.comp hρ,
    (hρf.mono fun b hb ↦ subset_closure hb).ofReal hρ,
    ⟨fun p ↦ (ρ p.1 ^ 1)⁻¹ • K.1 p, (h () 1).1, R, fun x u v huv ↦ ?_⟩,
    Subtype.ext (funext fun p ↦ ?_)⟩
  · exact (congrArg ((ρ x ^ 1)⁻¹ • ·) (hR x u v huv)).trans (smul_zero _)
  · obtain ⟨x, p⟩ := p
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    change K.1 (b, p) = ρ b * (ρ b ^ 1)⁻¹ • K.1 (b, p)
    by_cases hb : (b : B ⧸ Γ) ∈ closure C
    · have h₃ : K.1 (b, p) = 0 := h₂.eq_zero (x := (b, p)) ⟨hb, mem_univ _⟩
      rw [h₃, smul_zero, mul_zero]
    · rw [pow_one, Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (mt (hρC b).1 hb))]

variable (Γ) in
/-- The ideal of the families of kernels which are flat on `C`: all derivatives in the variables
`(x, u, v)`, including the function itself, vanish at the points with `x ∈ C`. -/
def flatKernels [FiniteDimensional ℝ B] (C : Set (B ⧸ Γ)) :
    NonUnitalSubalgebra ℂ (kernelFamilies Γ) where
  carrier := {K | IsFlatOn (fun p : B × ℝ × ℝ ↦ K.1 (p.1, p.2)) ({b : B | (b : B ⧸ Γ) ∈ C} ×ˢ univ)}
  add_mem' {K L} hK hL := hK.add hL K.2.1 L.2.1
  zero_mem' j p _ := by
    change iteratedFDeriv ℝ j (0 : B × ℝ × ℝ → ℂ) p = 0
    rw [iteratedFDeriv_zero]
    rfl
  mul_mem' {K L} hK _ := by
    obtain ⟨ρ, hρ, hρC, M, rfl⟩ := exists_eq_baseMul hK
    change IsFlatOn (fun p : B × ℝ × ℝ ↦ (baseMul ρ hρ M * L).1 (p.1, p.2)) _
    rw [baseMul_mul]
    exact isFlatOn_baseMul hρ hρC _
  smul_mem' c K hK := hK.mul_left K.2.1 (g := fun _ ↦ c) contDiff_const

variable [FiniteDimensional ℝ B]

theorem mem_flatKernels {C : Set (B ⧸ Γ)} {K : kernelFamilies Γ} : K ∈ flatKernels Γ C ↔
    IsFlatOn (fun p : B × ℝ × ℝ ↦ K.1 (p.1, p.2)) ({b : B | (b : B ⧸ Γ) ∈ C} ×ˢ univ) := .rfl

instance (C : Set (B ⧸ Γ)) : IsTwoSidedIdeal (flatKernels Γ C).toSubmodule where
  mul_mem_left L K hK := by
    obtain ⟨ρ, hρ, hρC, M, rfl⟩ := exists_eq_baseMul hK
    change IsFlatOn (fun p : B × ℝ × ℝ ↦ (L * baseMul ρ hρ M).1 (p.1, p.2)) _
    rw [mul_baseMul]
    exact isFlatOn_baseMul hρ hρC _
  mul_mem_right L K hK := by
    obtain ⟨ρ, hρ, hρC, M, rfl⟩ := exists_eq_baseMul hK
    change IsFlatOn (fun p : B × ℝ × ℝ ↦ (baseMul ρ hρ M * L).1 (p.1, p.2)) _
    rw [baseMul_mul]
    exact isFlatOn_baseMul hρ hρC _

/-- **Theorem 3.3** for the ideal `𝓙_C` of the families of kernels which are flat on a closed set
`C`: it is H-unital over every field `k ⊆ ℂ`, for example over `ℚ`. -/
theorem isHUnital_flatKernels {k : Type*} [Field k] [Algebra k ℂ] {C : Set (B ⧸ Γ)}
    (hC : IsClosed C) : IsHUnital k (flatKernels Γ C) := by
  refine isHUnital_of_leftFactor_ideal fun s ↦ ?_
  have hb (K : flatKernels Γ C) :
      ∃ R : ℝ, ∀ x u v, R < |u| ∨ R < |v| → K.1.1 (x, u, v) = 0 := K.1.2.2
  choose R hR using hb
  let a : ℝ := ∑ K ∈ s, |R K|
  have ha {K : flatKernels Γ C} (hK : K ∈ s) : R K ≤ a :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun K ↦ |R K|) (fun _ _ ↦ abs_nonneg _) hK)
  -- division by the square of a flat function `ρ` on the base
  obtain ⟨ρ, hρ, -, hρC, hρf, h⟩ := exists_flat_divisor_quotient (P := ℝ × ℝ) Γ hC
    (F := fun K : s ↦ K.1.1.1) (fun K ↦ K.1.1.2.1) fun K ↦ K.1.2
  let ρ' (x : B ⧸ Γ) : ℂ := ρ x
  have hρ' : ContDiff ℝ ∞ fun b : B ↦ ρ' b := Complex.ofRealCLM.contDiff.comp hρ
  have hρf' : IsFlatOn (fun b : B ↦ ρ' b) {b : B | (b : B ⧸ Γ) ∈ C} := hρf.ofReal hρ
  let F (K : s) (p : (B ⧸ Γ) × ℝ × ℝ) : ℂ := (ρ p.1 ^ 2)⁻¹ • K.1.1.1 p
  have hF (K : s) : ContDiff ℝ ∞ fun p : B × ℝ × ℝ ↦ F K (p.1, p.2) := (h K 2).1
  have hF₀ (K : s) (x : B ⧸ Γ) (u v : ℝ) (huv : a < |u| ∨ a < |v|) : F K (x, u, v) = 0 := by
    have h₁ : K.1.1.1 (x, u, v) = 0 :=
      hR K.1 x u v (huv.imp (ha K.2).trans_lt (ha K.2).trans_lt)
    exact (congrArg ((ρ x ^ 2)⁻¹ • ·) h₁).trans (smul_zero _)
  -- division by a kernel on the line
  obtain ⟨x₀, c, hx, hxc, hY, hxY, hinj⟩ := exists_kernel_division (P := B × ℝ) (ι := s) (a := a)
    (F := fun K q ↦ F K (q.2.1, q.1, q.2.2)) (fun K ↦ (hF K).comp
      ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
    fun K u p hu ↦ hF₀ K _ _ _ (.inl hu)
  let x₁ : kernelFamilies Γ := ⟨fun p ↦ x₀ p.2, hx.comp contDiff_snd,
    (hasCompactSupport_iff.1 hxc).imp fun _ h _ ↦ h⟩
  let y₁ (K : s) : kernelFamilies Γ :=
    ⟨fun p ↦ evenOp c (fun u ↦ F K (p.1, u, p.2.2)) p.2.1, (hY K).comp
      ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))), a, fun x u v huv ↦ by
      change evenOp c (fun u ↦ F K (x, u, v)) u = 0
      rcases huv with hu | hv
      · exact evenOp_eq_zero c (fun u hu ↦ hF₀ K x u v (.inl hu)) hu
      · have h₁ : (fun u ↦ F K (x, u, v)) = 0 := funext fun u ↦ hF₀ K x u v (.inr hv)
        rw [h₁, evenOp_zero, Pi.zero_apply]⟩
  have hx₁y₁ (K : s) : baseMul ρ' hρ' x₁ * baseMul ρ' hρ' (y₁ K) = K.1.1 := by
    rw [baseMul_mul, mul_baseMul]
    refine Subtype.ext (funext fun ⟨x, u, v⟩ ↦ ?_)
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ρ' b * (ρ' b * ∫ w, x₀ (u, w) * evenOp c (fun u ↦ F K (b, u, v)) w) = K.1.1.1 (b, u, v)
    rw [hxY K u (b, v)]
    change (ρ b : ℂ) * (ρ b * (ρ b ^ 2)⁻¹ • K.1.1.1 (b, u, v)) = K.1.1.1 (b, u, v)
    by_cases hb : (b : B ⧸ Γ) ∈ C
    · have h₁ : K.1.1.1 (b, u, v) = 0 := K.1.2.eq_zero (x := (b, u, v)) ⟨hb, mem_univ _⟩
      rw [h₁, smul_zero, mul_zero, mul_zero]
    · have h₁ : (ρ b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mt (hρC b).1 hb)
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp
  -- the right ideal of the families which vanish for `|u| > a`
  let W : Submodule k (flatKernels Γ C) :=
    { carrier := {K | ∀ x u v, a < |u| → K.1.1 (x, u, v) = 0}
      add_mem' := fun hK hL x u v hu ↦
        (congrArg₂ (· + ·) (hK x u v hu) (hL x u v hu)).trans (add_zero _)
      zero_mem' := fun _ _ _ _ ↦ rfl
      smul_mem' := fun c _ hK x u v hu ↦ (congrArg (c • ·) (hK x u v hu)).trans (smul_zero _) }
  refine ⟨⟨baseMul ρ' hρ' x₁, isFlatOn_baseMul hρ' hρf' x₁⟩, W,
    fun y hy d x u v hu ↦ integral_eq_zero_of_ae (.of_forall fun w ↦ ?_),
    fun y hy h₀ ↦ Subtype.ext (Subtype.ext (funext fun ⟨x, u, v⟩ ↦ ?_)), fun K hK ↦
      ⟨⟨baseMul ρ' hρ' (y₁ ⟨K, hK⟩), isFlatOn_baseMul hρ' hρf' _⟩, fun x u v hu ↦ ?_,
        Subtype.ext (hx₁y₁ ⟨K, hK⟩)⟩⟩
  · exact (congrArg (· * d.1.1 (x, w, v)) (hy x u w hu)).trans (zero_mul _)
  · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    by_cases hb : (b : B ⧸ Γ) ∈ C
    · exact y.2.eq_zero (x := (b, u, v)) ⟨hb, mem_univ _⟩
    · refine congrFun (hinj (fun w ↦ y.1.1 (b, w, v)) (y.1.2.1.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        (fun u hu ↦ hy b u v hu) fun u ↦ ?_) u
      have h₁ : baseMul ρ' hρ' (x₁ * y.1) = 0 :=
        (baseMul_mul ρ' hρ' x₁ y.1).symm.trans (congrArg Subtype.val h₀)
      exact (mul_eq_zero.1 (congrFun (congrArg Subtype.val h₁) ((b : B ⧸ Γ), u, v))).resolve_left
        (Complex.ofReal_ne_zero.2 (mt (hρC b).1 hb))
  · change ρ' x * evenOp c (fun u ↦ F ⟨K, hK⟩ (x, u, v)) u = 0
    rw [evenOp_eq_zero c (fun u hu ↦ hF₀ ⟨K, hK⟩ x u v (.inl hu)) hu, mul_zero]

/-- **Theorem 3.3** for the algebra `𝓓` of smooth families of kernels: it is H-unital over every
field `k ⊆ ℂ`, for example over `ℚ`. -/
theorem isHUnital_kernelFamilies {k : Type*} [Field k] [Algebra k ℂ] :
    IsHUnital k (kernelFamilies Γ) := by
  let i : kernelFamilies Γ →ₙₐ[k] flatKernels Γ (∅ : Set (B ⧸ Γ)) :=
    { toFun := fun K ↦ ⟨K, fun _ _ hp ↦ hp.1.elim⟩
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let r : flatKernels Γ (∅ : Set (B ⧸ Γ)) →ₙₐ[k] kernelFamilies Γ :=
    { toFun := Subtype.val
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (isHUnital_flatKernels isClosed_empty).of_retract i r fun _ ↦ rfl

/-- **Theorem 3.3** for the quotient `𝓓_C = 𝓓 / 𝓙_C`, where `C` is closed: it is H-unital over every
field `k ⊆ ℂ`, for example over `ℚ`. -/
theorem isHUnital_kernelFamilies_quotient {k : Type*} [Field k] [Algebra k ℂ] {C : Set (B ⧸ Γ)}
    (hC : IsClosed C) : IsHUnital k (kernelFamilies Γ ⧸ (flatKernels Γ C).toSubmodule) :=
  isHUnital_quotient _ (isHUnital_flatKernels hC) isHUnital_kernelFamilies

/-- **Theorem 3.3** for families over `ℝ ⧸ ℤ T`, which is a circle for `T ≠ 0` and the line for
`T = 0`: for every closed subset `C` the ideal `𝓙_C`, the algebra `𝓓` and the quotient
`𝓓_C = 𝓓 / 𝓙_C` are H-unital over every field `k ⊆ ℂ`, for example over `ℚ`. -/
theorem isHUnital_addCircle {k : Type*} [Field k] [Algebra k ℂ] {T : ℝ} {C : Set (AddCircle T)}
    (hC : IsClosed C) :
    IsHUnital k (flatKernels (AddSubgroup.zmultiples T) C) ∧
      IsHUnital k (kernelFamilies (AddSubgroup.zmultiples T)) ∧
      IsHUnital k (kernelFamilies (AddSubgroup.zmultiples T) ⧸
        (flatKernels (AddSubgroup.zmultiples T) C).toSubmodule) :=
  ⟨isHUnital_flatKernels hC, isHUnital_kernelFamilies, isHUnital_kernelFamilies_quotient hC⟩

end SmoothKernels
