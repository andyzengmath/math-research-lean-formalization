module

public import SmoothKernels.LineKernels

/-!
# Smooth families of kernels

Let `B` be a real normed space and `Γ` a subgroup. The main example is `B = ℝ` and `Γ = ℤ T` with
`T > 0`, where `B ⧸ Γ` is the circle `AddCircle T`. This file defines the algebra `kernelFamilies Γ`
of the smooth functions `K(x, u, v)` on `(B ⧸ Γ) × ℝ × ℝ` which vanish outside
`(B ⧸ Γ) × [-R, R] × [-R, R]` for some `R`, with the product
`(K L)(x, u, v) = ∫ K(x, u, w) L(x, w, v) dw`. For the circle this is `C_c^∞(S¹ × ℝ × ℝ)`, which is
denoted by `𝓓` in the paper *Negative algebraic K-theory of smooth kernel algebras*, see
`mem_kernelFamilies_addCircle`.
-/

@[expose] public section

open HUnital MeasureTheory Set
open scoped ContDiff

namespace SmoothKernels

universe u

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {Γ : AddSubgroup B}

variable (Γ) in
/-- The space of the functions `K(x, u, v)` on `(B ⧸ Γ) × ℝ × ℝ` which are smooth, as `Γ`-periodic
functions on `B × ℝ × ℝ`, and vanish outside `(B ⧸ Γ) × [-R, R] × [-R, R]` for some `R`. With the
product `(K L)(x, u, v) = ∫ K(x, u, w) L(x, w, v) dw` it is an algebra without unit. -/
def kernelFamilies : Submodule ℂ ((B ⧸ Γ) × ℝ × ℝ → ℂ) where
  carrier := {K | ContDiff ℝ ∞ (fun p : B × ℝ × ℝ ↦ K (p.1, p.2)) ∧
    ∃ R : ℝ, ∀ x u v, R < |u| ∨ R < |v| → K (x, u, v) = 0}
  add_mem' := by
    rintro K L ⟨hK, R, hR⟩ ⟨hL, S, hS⟩
    refine ⟨hK.add hL, max R S, fun x u v h ↦ ?_⟩
    have h₁ : R < |u| ∨ R < |v| := h.imp (le_max_left R S).trans_lt (le_max_left R S).trans_lt
    have h₂ : S < |u| ∨ S < |v| := h.imp (le_max_right R S).trans_lt (le_max_right R S).trans_lt
    exact (congrArg₂ (· + ·) (hR x u v h₁) (hS x u v h₂)).trans (add_zero _)
  zero_mem' := ⟨contDiff_const, 0, fun _ _ _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c K ⟨hK, R, hR⟩
    exact ⟨hK.const_smul c, R, fun x u v h ↦ (congrArg (c • ·) (hR x u v h)).trans (smul_zero c)⟩

theorem mem_kernelFamilies {K : (B ⧸ Γ) × ℝ × ℝ → ℂ} : K ∈ kernelFamilies Γ ↔
    ContDiff ℝ ∞ (fun p : B × ℝ × ℝ ↦ K (p.1, p.2)) ∧
      ∃ R : ℝ, ∀ x u v, R < |u| ∨ R < |v| → K (x, u, v) = 0 := .rfl

/-- If `B ⧸ Γ` is compact, the functions in `kernelFamilies Γ` are the smooth functions with compact
support on `(B ⧸ Γ) × ℝ × ℝ`. -/
theorem mem_kernelFamilies_iff_hasCompactSupport [CompactSpace (B ⧸ Γ)]
    {K : (B ⧸ Γ) × ℝ × ℝ → ℂ} : K ∈ kernelFamilies Γ ↔
      ContDiff ℝ ∞ (fun p : B × ℝ × ℝ ↦ K (p.1, p.2)) ∧ HasCompactSupport K := by
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨R, hR⟩
    refine .intro (isCompact_univ.prod ((isCompact_Icc (a := -R) (b := R)).prod
      (isCompact_Icc (a := -R) (b := R)))) fun p hp ↦ hR p.1 p.2.1 p.2.2 ?_
    by_cases h : |p.2.1| ≤ R
    · exact .inr (not_le.1 fun h₂ ↦ hp ⟨mem_univ _, abs_le.1 h, abs_le.1 h₂⟩)
    · exact .inl (not_le.1 h)
  · obtain ⟨R, hR⟩ := (h.image continuous_snd).isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨R, fun x u v huv ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_⟩
    have h₁ : max |u| |v| ≤ R := by simpa [Prod.norm_def] using hR (mem_image_of_mem Prod.snd h)
    exact huv.elim (((le_max_left _ _).trans h₁).not_gt) (((le_max_right _ _).trans h₁).not_gt)

/-- For the circle `ℝ ⧸ ℤ T` with `T > 0` the algebra `kernelFamilies` is `C_c^∞(S¹ × ℝ × ℝ)`. -/
theorem mem_kernelFamilies_addCircle {T : ℝ} [Fact (0 < T)] {K : AddCircle T × ℝ × ℝ → ℂ} :
    K ∈ kernelFamilies (AddSubgroup.zmultiples T) ↔
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ K (p.1, p.2)) ∧ HasCompactSupport K :=
  have : CompactSpace (ℝ ⧸ AddSubgroup.zmultiples T) := inferInstanceAs (CompactSpace (AddCircle T))
  mem_kernelFamilies_iff_hasCompactSupport

namespace kernelFamilies

/-- The value of a family of kernels at a point `x`. -/
def eval (x : B ⧸ Γ) (K : kernelFamilies Γ) : lineKernels := ⟨fun p ↦ K.1 (x, p), by
  obtain ⟨R, hR⟩ := K.2.2
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨K.2.1.comp (contDiff_const.prodMk contDiff_id), hasCompactSupport_iff.2 ⟨R, hR b⟩⟩⟩

theorem ext_eval {K L : kernelFamilies Γ} (h : ∀ x, eval x K = eval x L) : K = L :=
  Subtype.ext <| funext fun p ↦ congrFun (congrArg Subtype.val (h p.1)) p.2

/-- The product `(K L)(x, u, v) = ∫ K(x, u, w) L(x, w, v) dw`. -/
noncomputable instance : Mul (kernelFamilies Γ) where
  mul K L := ⟨fun p ↦ ∫ w, K.1 (p.1, p.2.1, w) * L.1 (p.1, w, p.2.2), by
    obtain ⟨R, hR⟩ := K.2.2
    obtain ⟨S, hS⟩ := L.2.2
    refine ⟨contDiff_integral (R := R) (f := fun (p : B × ℝ × ℝ) w ↦
      K.1 (p.1, p.2.1, w) * L.1 (p.1, w, p.2.2)) ?_ fun p w hw ↦ by
        rw [hR _ _ _ (.inr hw), zero_mul], max R S, fun x u v huv ↦ ?_⟩
    · exact (K.2.1.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))).mul
          (L.2.1.comp ((contDiff_fst.comp contDiff_fst).prodMk
            (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
    · refine integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)
      change K.1 (x, u, w) * L.1 (x, w, v) = 0
      rcases huv with h | h
      · rw [hR x u w (.inl ((le_max_left _ _).trans_lt h)), zero_mul]
      · rw [hS x w v (.inr ((le_max_right _ _).trans_lt h)), mul_zero]⟩

theorem mul_apply (K L : kernelFamilies Γ) (x : B ⧸ Γ) (u v : ℝ) :
    (K * L).1 (x, u, v) = ∫ w, K.1 (x, u, w) * L.1 (x, w, v) := rfl

/-- The families of kernels form an algebra without unit. The operations are those of `lineKernels`
at every point of `B ⧸ Γ`. -/
noncomputable instance : NonUnitalRing (kernelFamilies Γ) :=
  { (inferInstance : AddCommGroup (kernelFamilies Γ)) with
    mul := (· * ·)
    left_distrib := fun K L M ↦ ext_eval fun x ↦ mul_add (eval x K) (eval x L) (eval x M)
    right_distrib := fun K L M ↦ ext_eval fun x ↦ add_mul (eval x K) (eval x L) (eval x M)
    zero_mul := fun K ↦ ext_eval fun x ↦ zero_mul (eval x K)
    mul_zero := fun K ↦ ext_eval fun x ↦ mul_zero (eval x K)
    mul_assoc := fun K L M ↦ ext_eval fun x ↦ mul_assoc (eval x K) (eval x L) (eval x M) }

section Scalars

variable {k : Type*} [CommRing k] [Algebra k ℂ]

instance : IsScalarTower k (kernelFamilies Γ) (kernelFamilies Γ) :=
  ⟨fun c K L ↦ ext_eval fun x ↦ smul_mul_assoc c (eval x K) (eval x L)⟩

instance : SMulCommClass k (kernelFamilies Γ) (kernelFamilies Γ) :=
  ⟨fun c K L ↦ ext_eval fun x ↦ (mul_smul_comm c (eval x K) (eval x L)).symm⟩

end Scalars

/-- The product of a family of kernels with a smooth function on `B ⧸ Γ`. -/
def baseMul (ρ : B ⧸ Γ → ℂ) (hρ : ContDiff ℝ ∞ fun b : B ↦ ρ b) (K : kernelFamilies Γ) :
    kernelFamilies Γ := ⟨fun p ↦ ρ p.1 * K.1 p, (hρ.comp contDiff_fst).mul K.2.1, by
  obtain ⟨R, hR⟩ := K.2.2
  exact ⟨R, fun x u v h ↦ (congrArg (ρ x * ·) (hR x u v h)).trans (mul_zero _)⟩⟩

theorem baseMul_mul (ρ : B ⧸ Γ → ℂ) (hρ : ContDiff ℝ ∞ fun b : B ↦ ρ b)
    (K L : kernelFamilies Γ) : baseMul ρ hρ K * L = baseMul ρ hρ (K * L) :=
  ext_eval fun x ↦ smul_mul_assoc (ρ x) (eval x K) (eval x L)

theorem mul_baseMul (ρ : B ⧸ Γ → ℂ) (hρ : ContDiff ℝ ∞ fun b : B ↦ ρ b)
    (K L : kernelFamilies Γ) : K * baseMul ρ hρ L = baseMul ρ hρ (K * L) :=
  ext_eval fun x ↦ mul_smul_comm (ρ x) (eval x K) (eval x L)

end kernelFamilies

end SmoothKernels
