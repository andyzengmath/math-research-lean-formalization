module

public import SmoothKernels.LineKernels

/-!
# Formal power series of smooth kernels with common support

This file defines the algebra `formalKernels` of the formal power series `∑ K_j y ^ j` whose
coefficients `K_j` are smooth kernels on the line with a common bounded support: there is one number
`R` such that all `K_j` vanish outside `[-R, R] × [-R, R]`. The product is
`(K L)_n = ∑_{i + j = n} K_i L_j`. In the paper *Negative algebraic K-theory of smooth kernel
algebras* this algebra is denoted by `𝓣`.

The file proves Theorem 3.3 of the paper for `𝓣`: it is H-unital (`isHUnital_formalKernels`). The
paper deduces this from an isomorphism with the algebra of families of kernels modulo the families
which are flat at one point. Here the division of kernels on the line
(`lineKernels.exists_left_division`) is applied to all coefficients of finitely many series at once.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ContDiff

namespace SmoothKernels

/-- The space of the sequences `K_0, K_1, …` in `C_c^∞(ℝ × ℝ)` which vanish outside one square
`[-R, R] × [-R, R]`. The sequence stands for the formal power series `∑ K_j y ^ j`. With the product
`(K L)_n = ∑_{i + j = n} K_i L_j` it is an algebra without unit. -/
def formalKernels : Submodule ℂ (ℕ → lineKernels) where
  carrier := {K | ∃ R : ℝ, ∀ j u v, R < |u| ∨ R < |v| → (K j).1 (u, v) = 0}
  add_mem' := by
    rintro K L ⟨R, hR⟩ ⟨S, hS⟩
    refine ⟨max R S, fun j u v h ↦ ?_⟩
    have h₁ : R < |u| ∨ R < |v| := h.imp (le_max_left R S).trans_lt (le_max_left R S).trans_lt
    have h₂ : S < |u| ∨ S < |v| := h.imp (le_max_right R S).trans_lt (le_max_right R S).trans_lt
    exact (congrArg₂ (· + ·) (hR j u v h₁) (hS j u v h₂)).trans (add_zero _)
  zero_mem' := ⟨0, fun _ _ _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c K ⟨R, hR⟩
    exact ⟨R, fun j u v h ↦ (congrArg (c • ·) (hR j u v h)).trans (smul_zero c)⟩

theorem mem_formalKernels {K : ℕ → lineKernels} : K ∈ formalKernels ↔
    ∃ R : ℝ, ∀ j u v, R < |u| ∨ R < |v| → (K j).1 (u, v) = 0 := .rfl

namespace lineKernels

theorem sum_apply {ι : Type*} (s : Finset ι) (K : ι → lineKernels) (p : ℝ × ℝ) :
    (∑ i ∈ s, K i).1 p = ∑ i ∈ s, (K i).1 p := by
  rw [Submodule.coe_sum, Finset.sum_apply]

end lineKernels

namespace formalKernels

/-- The product `(K L)_n = ∑_{i + j = n} K_i L_j`. -/
noncomputable instance : Mul formalKernels where
  mul K L := ⟨fun n ↦ ∑ p ∈ antidiagonal n, K.1 p.1 * L.1 p.2, by
    obtain ⟨R, hR⟩ := K.2
    obtain ⟨S, hS⟩ := L.2
    refine ⟨max R S, fun n u v huv ↦ ?_⟩
    rw [lineKernels.sum_apply]
    refine sum_eq_zero fun p _ ↦ lineKernels.mul_apply_eq_zero ?_
    exact huv.imp (fun h w ↦ hR _ u w (.inl ((le_max_left _ _).trans_lt h)))
      fun h w ↦ hS _ w v (.inr ((le_max_right _ _).trans_lt h))⟩

theorem mul_apply (K L : formalKernels) (n : ℕ) :
    (K * L).1 n = ∑ p ∈ antidiagonal n, K.1 p.1 * L.1 p.2 := rfl

/-- The formal power series of kernels with common support form an algebra without unit. -/
noncomputable instance : NonUnitalRing formalKernels :=
  { (inferInstance : AddCommGroup formalKernels) with
    mul := (· * ·)
    left_distrib := fun K L M ↦ Subtype.ext <| funext fun n ↦ by
      change ∑ p ∈ antidiagonal n, K.1 p.1 * (L.1 p.2 + M.1 p.2) =
        ∑ p ∈ antidiagonal n, K.1 p.1 * L.1 p.2 + ∑ p ∈ antidiagonal n, K.1 p.1 * M.1 p.2
      simp only [mul_add, sum_add_distrib]
    right_distrib := fun K L M ↦ Subtype.ext <| funext fun n ↦ by
      change ∑ p ∈ antidiagonal n, (K.1 p.1 + L.1 p.1) * M.1 p.2 =
        ∑ p ∈ antidiagonal n, K.1 p.1 * M.1 p.2 + ∑ p ∈ antidiagonal n, L.1 p.1 * M.1 p.2
      simp only [add_mul, sum_add_distrib]
    zero_mul := fun K ↦ Subtype.ext <| funext fun n ↦ by
      change ∑ p ∈ antidiagonal n, (0 : lineKernels) * K.1 p.2 = 0
      exact sum_eq_zero fun p _ ↦ zero_mul (K.1 p.2)
    mul_zero := fun K ↦ Subtype.ext <| funext fun n ↦ by
      change ∑ p ∈ antidiagonal n, K.1 p.1 * (0 : lineKernels) = 0
      exact sum_eq_zero fun p _ ↦ mul_zero (K.1 p.1)
    mul_assoc := fun K L M ↦ Subtype.ext <| funext fun n ↦ by
      change ∑ p ∈ antidiagonal n, (∑ q ∈ antidiagonal p.1, K.1 q.1 * L.1 q.2) * M.1 p.2 =
        ∑ p ∈ antidiagonal n, K.1 p.1 * ∑ q ∈ antidiagonal p.2, L.1 q.1 * M.1 q.2
      simp only [sum_mul, mul_sum, sum_sigma']
      apply sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
        (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;> aesop (add simp [add_assoc, mul_assoc]) }

section Scalars

variable {k : Type*} [CommRing k] [Algebra k ℂ]

instance : IsScalarTower k formalKernels formalKernels :=
  ⟨fun c K L ↦ Subtype.ext <| funext fun n ↦ by
    change ∑ p ∈ antidiagonal n, (c • K.1 p.1) * L.1 p.2 =
      c • ∑ p ∈ antidiagonal n, K.1 p.1 * L.1 p.2
    rw [smul_sum]
    exact sum_congr rfl fun p _ ↦ smul_mul_assoc c (K.1 p.1) (L.1 p.2)⟩

instance : SMulCommClass k formalKernels formalKernels :=
  ⟨fun c K L ↦ Subtype.ext <| funext fun n ↦ by
    change c • ∑ p ∈ antidiagonal n, K.1 p.1 * L.1 p.2 =
      ∑ p ∈ antidiagonal n, K.1 p.1 * (c • L.1 p.2)
    rw [smul_sum]
    exact sum_congr rfl fun p _ ↦ (mul_smul_comm c (K.1 p.1) (L.1 p.2)).symm⟩

end Scalars

/-- The constant power series with the coefficient `K`. -/
def const (K : lineKernels) : formalKernels := ⟨fun | 0 => K | _ + 1 => 0, by
  obtain ⟨R, hR⟩ := lineKernels.exists_bound K
  refine ⟨R, fun j u v h ↦ ?_⟩
  cases j with
  | zero => exact hR u v h
  | succ j => rfl⟩

theorem const_mul_apply (K : lineKernels) (L : formalKernels) (n : ℕ) :
    (const K * L).1 n = K * L.1 n := by
  rw [mul_apply, sum_eq_single (0, n)]
  · rfl
  · rintro ⟨i, j⟩ hij h
    cases i with
    | zero => exact (h (by simpa using hij)).elim
    | succ i => exact zero_mul (L.1 j)
  · exact fun h ↦ (h (by simp)).elim

end formalKernels

/-- **Theorem 3.3** for the algebra `𝓣` of formal power series of kernels with common support: it is
H-unital over every field `k ⊆ ℂ`, for example over `ℚ`. -/
theorem isHUnital_formalKernels {k : Type*} [Field k] [Algebra k ℂ] :
    HUnital.IsHUnital k formalKernels := by
  refine isHUnital_of_leftFactor_ideal fun s ↦ ?_
  have hb (K : formalKernels) : ∃ R : ℝ, ∀ j u v, R < |u| ∨ R < |v| → (K.1 j).1 (u, v) = 0 := K.2
  choose R hR using hb
  let a : ℝ := ∑ K ∈ s, |R K|
  have ha {K : formalKernels} (hK : K ∈ s) : R K ≤ a :=
    (le_abs_self _).trans (single_le_sum (f := fun K ↦ |R K|) (fun _ _ ↦ abs_nonneg _) hK)
  -- division of all coefficients of the given series
  obtain ⟨x, y, hxy, hy, hinj⟩ := lineKernels.exists_left_division (a := a)
    (fun i : s × ℕ ↦ i.1.1.1 i.2) fun i u v huv ↦
      hR i.1.1 i.2 u v (huv.imp (ha i.1.2).trans_lt (ha i.1.2).trans_lt)
  -- the right ideal of the series whose coefficients vanish for `|u| > a`
  let W : Submodule k formalKernels :=
    { carrier := {K | ∀ j u v, a < |u| → (K.1 j).1 (u, v) = 0}
      add_mem' := fun hK hL j u v hu ↦
        (congrArg₂ (· + ·) (hK j u v hu) (hL j u v hu)).trans (add_zero _)
      zero_mem' := fun _ _ _ _ ↦ rfl
      smul_mem' := fun c _ hK j u v hu ↦ (congrArg (c • ·) (hK j u v hu)).trans (smul_zero _) }
  refine ⟨formalKernels.const x, W, fun z hz d n u v hu ↦ ?_,
    fun z hz h ↦ Subtype.ext (funext fun n ↦ hinj (z.1 n) (hz n) ?_), fun K hK ↦
      ⟨⟨fun j ↦ y (⟨K, hK⟩, j), a, fun j ↦ hy (⟨K, hK⟩, j)⟩,
        fun j u v hu ↦ hy (⟨K, hK⟩, j) u v (.inl hu), Subtype.ext (funext fun n ↦ ?_)⟩⟩
  · rw [formalKernels.mul_apply, lineKernels.sum_apply]
    exact sum_eq_zero fun p _ ↦ lineKernels.mul_apply_eq_zero (.inl fun w ↦ hz _ u w hu)
  · exact (formalKernels.const_mul_apply x z n).symm.trans (congrFun (congrArg Subtype.val h) n)
  · exact (formalKernels.const_mul_apply x _ n).trans (hxy (⟨K, hK⟩, n))

end SmoothKernels
