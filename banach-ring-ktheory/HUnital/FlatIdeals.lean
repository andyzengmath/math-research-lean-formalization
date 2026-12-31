module

public import HUnital.FlatDivision
public import HUnital.Insertion
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Ideals of flat functions are H-unital

Let `C` be a closed subset of a real normed space `B` of finite dimension. The smooth functions
`B → ℂ` which vanish on `C` with all their derivatives form an ideal `J_C^∞(B)` in the algebra of
smooth functions, here `flatFunctions C`, see `mem_flatFunctions` and `mul_mem_flatFunctions`. It is
H-unital over every subfield `k` of `ℂ`, in particular over `ℚ` (`isHUnital_flatFunctions`). The
same holds for functions on the quotient of `B` by a subgroup, in particular on the circle
(`isHUnital_flatFunctions_addCircle`).

This is the first part of Lemma A.2 of the paper *Negative algebraic K-theory of smooth kernel
algebras*, label `lem:scalar-flat-ideal-hunital`. The second part is in `HUnital.IntervalIdeal`.

By `exists_flat_divisor_base` finitely many elements of the ideal have a common factor `ρ` in the
ideal which is positive outside `C`. The multiplication by `ρ` is injective on the ideal, so
`isHUnital_of_leftFactor` applies.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace HUnital

universe u

section FlatOn

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}

theorem IsFlatOn.add {f g : X → ℂ} (hf : IsFlatOn f A) (hg : IsFlatOn g A) (hf' : ContDiff ℝ ∞ f)
    (hg' : ContDiff ℝ ∞ g) : IsFlatOn (f + g) A := by
  intro j x hx
  rw [iteratedFDeriv_add_apply (hf'.of_le (by exact_mod_cast le_top)).contDiffAt
    (hg'.of_le (by exact_mod_cast le_top)).contDiffAt, hf j x hx, hg j x hx, add_zero]

/-- If `f` and `g` are smooth and `f` is flat, then `g * f` is flat. -/
theorem IsFlatOn.mul_left {f g : X → ℂ} (hf : IsFlatOn f A) (hf' : ContDiff ℝ ∞ f)
    (hg' : ContDiff ℝ ∞ g) : IsFlatOn (g * f) A := by
  intro j x hx
  refine norm_le_zero_iff.1 ((norm_iteratedFDeriv_mul_le (n := j) hg' hf' x
    (by exact_mod_cast le_top)).trans (Finset.sum_nonpos fun i _ ↦ ?_))
  rw [hf (j - i) x hx, norm_zero, mul_zero]

theorem IsFlatOn.ofReal {f : X → ℝ} (hf : IsFlatOn f A) (hf' : ContDiff ℝ ∞ f) :
    IsFlatOn (fun x ↦ (f x : ℂ)) A := by
  intro j x hx
  refine (Complex.ofRealCLM.iteratedFDeriv_comp_left hf'.contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  rw [hf j x hx]
  ext v
  exact Complex.ofReal_zero

end FlatOn

section Subalgebra

variable {k A : Type*} [CommRing k] [Algebra k ℂ] [NonUnitalRing A] [Module ℂ A] [Module k A]
  [IsScalarTower k ℂ A]

/-- Let `k` be a commutative ring which acts on `A` through a homomorphism `k → ℂ`, for example a
subfield of `ℂ`. If the multiplication of `A` is bilinear over `k`, then so is the multiplication of
a complex subalgebra `S` without unit. This instance is about the first factor, and the next one is
about the second factor. -/
instance [IsScalarTower k A A] (S : NonUnitalSubalgebra ℂ A) : IsScalarTower k S S :=
  ⟨fun c x y ↦ Subtype.ext (smul_mul_assoc c x.1 y.1)⟩

instance [SMulCommClass k A A] (S : NonUnitalSubalgebra ℂ A) : SMulCommClass k S S :=
  ⟨fun c x y ↦ Subtype.ext (mul_smul_comm c x.1 y.1).symm⟩

end Subalgebra

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The algebra `J_C^∞(B)` of the smooth functions `B → ℂ` which are flat on `C`, that is, vanish on
`C` with all their derivatives. -/
def flatFunctions (C : Set B) : NonUnitalSubalgebra ℂ (B → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ IsFlatOn f C}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2 hf.1 hg.1⟩
  zero_mem' := ⟨contDiff_const, fun j x _ ↦ by rw [iteratedFDeriv_zero]; rfl⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hg.2.mul_left hg.1 hf.1⟩
  smul_mem' c f hf := ⟨contDiff_const.mul hf.1, hf.2.mul_left hf.1 (g := fun _ ↦ c) contDiff_const⟩

theorem mem_flatFunctions {C : Set B} {f : B → ℂ} :
    f ∈ flatFunctions C ↔ ContDiff ℝ ∞ f ∧ IsFlatOn f C := .rfl

/-- `J_C^∞(B)` is an ideal in the algebra of smooth functions. -/
theorem mul_mem_flatFunctions {C : Set B} {f g : B → ℂ} (hg : ContDiff ℝ ∞ g)
    (hf : f ∈ flatFunctions C) : g * f ∈ flatFunctions C := ⟨hg.mul hf.1, hf.2.mul_left hf.1 hg⟩

/-- On the line, a smooth function `f` is flat on `C` if and only if `f⁽ʲ⁾(x) = 0` for all `x ∈ C`
and all `j ≥ 0`. -/
theorem mem_flatFunctions_real {C : Set ℝ} {f : ℝ → ℂ} :
    f ∈ flatFunctions C ↔ ContDiff ℝ ∞ f ∧ ∀ (j : ℕ), ∀ x ∈ C, iteratedDeriv j f x = 0 :=
  and_congr_right fun _ ↦ forall_congr' fun j ↦ forall₂_congr fun x _ ↦ by
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]

/-- The first part of **Lemma A.2**, for the line and more generally for a space `B` of finite
dimension: the ideal `J_C^∞(B)` of a closed set `C` is H-unital over every field `k ⊆ ℂ`, for
example over `ℚ`. -/
theorem isHUnital_flatFunctions {k : Type*} [Field k] [Algebra k ℂ] [FiniteDimensional ℝ B]
    {C : Set B} (hC : IsClosed C) : IsHUnital k (flatFunctions C) := by
  refine isHUnital_of_leftFactor fun s ↦ ?_
  obtain ⟨ρ, hρ, -, hρC, hρf, -, h⟩ := exists_flat_divisor_base hC (F := fun f : s ↦ f.1.1)
    (fun f ↦ f.1.2.1) fun f ↦ f.1.2.2
  refine ⟨⟨fun x ↦ (ρ x : ℂ), Complex.ofRealCLM.contDiff.comp hρ, hρf.ofReal hρ⟩, fun g hg ↦ ?_,
    fun f hf ↦ ⟨⟨fun x ↦ (ρ x ^ 1)⁻¹ • f.1 x, h ⟨f, hf⟩ 1⟩, Subtype.ext (funext fun x ↦ ?_)⟩⟩
  · refine Subtype.ext (funext fun x ↦ ?_)
    by_cases hx : x ∈ C
    · exact g.2.2.eq_zero hx
    · exact (mul_eq_zero.1 (congrFun (congrArg Subtype.val hg) x)).resolve_left
        (Complex.ofReal_ne_zero.2 (mt (hρC x).1 hx))
  · change (ρ x : ℂ) * (ρ x ^ 1)⁻¹ • f.1 x = f.1 x
    by_cases hx : x ∈ C
    · rw [f.2.2.eq_zero hx, smul_zero, mul_zero]
    · rw [pow_one, Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (mt (hρC x).1 hx))]

/-- The algebra `J_C^∞(B ⧸ Γ)` of the functions on the quotient of `B` by a subgroup `Γ` which are
smooth and flat on `C`. Both conditions are formulated for the `Γ`-periodic function on `B`. -/
def flatFunctionsQuotient (Γ : AddSubgroup B) (C : Set (B ⧸ Γ)) :
    NonUnitalSubalgebra ℂ (B ⧸ Γ → ℂ) where
  carrier := {f | (fun x : B ↦ f x) ∈ flatFunctions {x : B | (x : B ⧸ Γ) ∈ C}}
  add_mem' hf hg := (flatFunctions _).add_mem hf hg
  zero_mem' := (flatFunctions _).zero_mem
  mul_mem' hf hg := (flatFunctions _).mul_mem hf hg
  smul_mem' c _ hf := (flatFunctions _).smul_mem c hf

/-- On the circle `ℝ ⧸ ℤ T`, a function `f` belongs to `J_C^∞` if and only if the periodic function
on the line is smooth and vanishes with all its derivatives at the points over `C`. -/
theorem mem_flatFunctionsQuotient_addCircle {T : ℝ} {C : Set (AddCircle T)} {f : AddCircle T → ℂ} :
    f ∈ flatFunctionsQuotient (AddSubgroup.zmultiples T) C ↔ ContDiff ℝ ∞ (fun x : ℝ ↦ f x) ∧
      ∀ (j : ℕ) (x : ℝ), (x : AddCircle T) ∈ C → iteratedDeriv j (fun x : ℝ ↦ f x) x = 0 :=
  mem_flatFunctions_real

/-- The analogue of the first part of **Lemma A.2** for the quotient of `B` by a subgroup. -/
theorem isHUnital_flatFunctionsQuotient {k : Type*} [Field k] [Algebra k ℂ] [FiniteDimensional ℝ B]
    (Γ : AddSubgroup B) {C : Set (B ⧸ Γ)} (hC : IsClosed C) :
    IsHUnital k (flatFunctionsQuotient Γ C) := by
  refine isHUnital_of_leftFactor fun s ↦ ?_
  obtain ⟨ρ, hρ, -, hρC, hρf, h⟩ := exists_flat_divisor_quotient (P := ℝ) Γ hC
    (F := fun (f : s) p ↦ f.1.1 p.1) (fun f ↦ f.1.2.1.comp contDiff_fst) fun f ↦
      (f.1.2.2.comp_clm f.1.2.1 (ContinuousLinearMap.fst ℝ B ℝ)).mono fun p hp ↦ hp.1
  refine ⟨⟨fun x ↦ (ρ x : ℂ), Complex.ofRealCLM.contDiff.comp hρ, hρf.ofReal hρ⟩, fun g hg ↦ ?_,
    fun f hf ↦ ⟨⟨fun x ↦ (ρ x ^ 1)⁻¹ • f.1 x,
      (h ⟨f, hf⟩ 1).1.comp (ContinuousLinearMap.inl ℝ B ℝ).contDiff,
      ((h ⟨f, hf⟩ 1).2.1.comp_clm (h ⟨f, hf⟩ 1).1 (ContinuousLinearMap.inl ℝ B ℝ)).mono fun x hx ↦
        ⟨hx, mem_univ _⟩⟩, Subtype.ext (funext fun x ↦ ?_)⟩⟩
  · refine Subtype.ext (funext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    by_cases hx : (x : B ⧸ Γ) ∈ C
    · exact g.2.2.eq_zero (x := x) hx
    · exact (mul_eq_zero.1 (congrFun (congrArg Subtype.val hg) (x : B ⧸ Γ))).resolve_left
        (Complex.ofReal_ne_zero.2 (mt (hρC x).1 hx))
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (ρ x : ℂ) * (ρ x ^ 1)⁻¹ • f.1 x = f.1 x
    by_cases hx : (x : B ⧸ Γ) ∈ C
    · have h₀ : f.1 x = 0 := f.2.2.eq_zero (x := x) hx
      rw [h₀, smul_zero, mul_zero]
    · rw [pow_one, Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (mt (hρC x).1 hx))]

/-- The first part of **Lemma A.2** for the circle `ℝ ⧸ ℤ T`, where `T ≠ 0`. For `T = 0` the
quotient is the line. -/
theorem isHUnital_flatFunctions_addCircle {k : Type*} [Field k] [Algebra k ℂ] {T : ℝ}
    {C : Set (AddCircle T)} (hC : IsClosed C) :
    IsHUnital k (flatFunctionsQuotient (AddSubgroup.zmultiples T) C) :=
  isHUnital_flatFunctionsQuotient _ hC

end HUnital
