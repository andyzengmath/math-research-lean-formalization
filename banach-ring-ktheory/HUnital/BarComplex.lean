module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Tactic.Abel

/-!
# The bar complex of an algebra without unit

Let `D` be an algebra over a commutative ring `k`, possibly without unit. Its bar complex
`barComplex k D` has the tensor power `D^{⊗m}` over `k` in degree `m ≥ 1` and zero in degree `0`.
The differential is the alternating sum of the products of adjacent factors (`barDiff_tprod`):

`b (d₁ ⊗ ⋯ ⊗ dₘ) = ∑ (-1)^{j-1} d₁ ⊗ ⋯ ⊗ dⱼ dⱼ₊₁ ⊗ ⋯ ⊗ dₘ`, the sum over `1 ≤ j < m`.

The algebra `D` is *H-unital* over `k` if this complex is acyclic (`IsHUnital`). The main results of
the library are about algebras over a field, as in the papers. Over other rings the usual definition
of H-unital algebras can be stronger: the complex must stay acyclic after the tensor product with
every `k`-module.

For `m ≥ 1` the differential in degree `m + 1` is `barDiff m : D^{⊗(m+1)} → D^{⊗m}`. The definition
is recursive: `b (d ⊗ x) = d · x - d ⊗ b x` for `x` of positive length, where `d · x` multiplies the
first factor of `x` by `d`. The isomorphism `cons : M ⊗ M^{⊗m} ≃ M^{⊗(m+1)}` is used to split off
the first factor.
-/

@[expose] public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace HUnital

universe u v

section Cons

variable {k : Type*} [CommRing k] {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M']

/-- The isomorphism `M ⊗ M^{⊗m} ≃ M^{⊗(m+1)}`, `d ⊗ (d₁ ⊗ ⋯ ⊗ dₘ) ↦ d ⊗ d₁ ⊗ ⋯ ⊗ dₘ`. -/
noncomputable def cons (m : ℕ) : M ⊗[k] ⨂[k]^m M ≃ₗ[k] ⨂[k]^(m + 1) M :=
  .ofLinearMap
    (TensorProduct.lift ((PiTensorProduct.lift (R := k)).toLinearMap ∘ₗ
      (tprod k (s := fun _ : Fin (m + 1) ↦ M)).curryLeft))
    (PiTensorProduct.lift (LinearMap.uncurryLeft
      { toFun d := (TensorProduct.mk k M (⨂[k]^m M) d).compMultilinearMap (tprod k)
        map_add' d d' := by ext x; simp
        map_smul' c d := by ext x; simp [TensorProduct.smul_tmul'] }))
    (by ext x; simp [LinearMap.uncurryLeft_apply])
    (TensorProduct.ext (LinearMap.ext fun d ↦ PiTensorProduct.ext (MultilinearMap.ext fun x ↦ by
      simp [LinearMap.uncurryLeft_apply])))

theorem cons_tmul_tprod (m : ℕ) (d : M) (x : Fin m → M) :
    cons (k := k) m (d ⊗ₜ tprod k x) = tprod k (Fin.cons d x : Fin (m + 1) → M) := by
  simp [cons]

theorem tprod_eq_cons (m : ℕ) (x : Fin (m + 1) → M) :
    tprod k x = cons (k := k) m (x 0 ⊗ₜ tprod k (Fin.tail x)) := by
  rw [cons_tmul_tprod, Fin.cons_self_tail]

/-- Two linear maps on `M^{⊗(m+1)}` agree if they agree on all `d ⊗ y`. -/
theorem hom_ext_cons {N : Type*} [AddCommGroup N] [Module k N] {m : ℕ}
    {f g : ⨂[k]^(m + 1) M →ₗ[k] N} (h : ∀ d y, f (cons m (d ⊗ₜ y)) = g (cons m (d ⊗ₜ y))) :
    f = g := by
  have : f ∘ₗ (cons m).toLinearMap = g ∘ₗ (cons m).toLinearMap := TensorProduct.ext' h
  ext1
  refine MultilinearMap.ext fun x ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, tprod_eq_cons]
  exact h _ _

/-- The map of tensor powers which is induced by a linear map `f : M → M'` applies `f` to the first
factor and the induced map to the product of the others. -/
theorem map_cons (f : M →ₗ[k] M') (m : ℕ) (d : M) (y : ⨂[k]^m M) :
    PiTensorProduct.map (fun _ ↦ f) (cons m (d ⊗ₜ y)) =
      cons (k := k) m (f d ⊗ₜ PiTensorProduct.map (fun _ ↦ f) y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul, cons_tmul_tprod, map_tprod, map_smul,
      map_tprod, TensorProduct.tmul_smul, map_smul, cons_tmul_tprod]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

end Cons

section Differential

variable {k : Type*} [CommRing k] {D : Type*} [NonUnitalRing D] [Module k D]
  [IsScalarTower k D D] [SMulCommClass k D D]

/-- The product of the first two factors, `d ⊗ (d₁ ⊗ ⋯ ⊗ dₘ₊₁) ↦ d d₁ ⊗ d₂ ⊗ ⋯ ⊗ dₘ₊₁`. -/
noncomputable def mulFirst (m : ℕ) : D ⊗[k] ⨂[k]^(m + 1) D →ₗ[k] ⨂[k]^(m + 1) D :=
  (cons m).toLinearMap ∘ₗ (LinearMap.mul' k D).rTensor _ ∘ₗ
    (TensorProduct.assoc k D D _).symm.toLinearMap ∘ₗ (cons m).symm.toLinearMap.lTensor D

@[simp]
theorem mulFirst_tmul_cons (m : ℕ) (d d' : D) (y : ⨂[k]^m D) :
    mulFirst m (d ⊗ₜ cons m (d' ⊗ₜ y)) = cons m ((d * d') ⊗ₜ y) := by
  simp [mulFirst]

/-- The differential `D^{⊗(m+1)} → D^{⊗m}` of the bar complex for `m ≥ 1`, defined by the recursion
`b (d ⊗ x) = d · x - d ⊗ b x` for `x` of positive length. See `barDiff_tprod` for the formula. For
`m = 0` it is the zero map to `D^{⊗0}`, which is `k` and not the module `0` of the bar complex. -/
noncomputable def barDiff : (m : ℕ) → ⨂[k]^(m + 1) D →ₗ[k] ⨂[k]^m D
  | 0 => 0
  | m + 1 => (mulFirst m - (cons m).toLinearMap ∘ₗ (barDiff m).lTensor D) ∘ₗ
      (cons (m + 1)).symm.toLinearMap

@[simp]
theorem barDiff_zero : barDiff (k := k) (D := D) 0 = 0 := rfl

theorem barDiff_succ_cons (m : ℕ) (d : D) (x : ⨂[k]^(m + 1) D) :
    barDiff (m + 1) (cons (m + 1) (d ⊗ₜ x)) =
      mulFirst m (d ⊗ₜ x) - cons m (d ⊗ₜ barDiff m x) := by
  simp [barDiff]

/-- The differential is the alternating sum of the products of adjacent factors. -/
theorem barDiff_tprod (m : ℕ) (x : Fin (m + 1) → D) :
    barDiff m (tprod k x) = ∑ j : Fin m, (-1 : k) ^ (j : ℕ) •
      tprod k (j.castSucc.contractNth (· * ·) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tprod_eq_cons, barDiff_succ_cons, ih, Fin.sum_univ_succ, tprod_eq_cons m (Fin.tail x),
      mulFirst_tmul_cons, sub_eq_add_neg, TensorProduct.tmul_sum, map_sum, ← Finset.sum_neg_distrib]
    congr 1
    · rw [cons_tmul_tprod]
      simp only [Fin.val_zero, pow_zero, one_smul]
      congr 1
      ext i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [Fin.contractNth, Fin.tail]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, map_smul, cons_tmul_tprod, Fin.val_succ, pow_succ, mul_neg_one,
        neg_smul]
      congr 3
      ext i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [Fin.contractNth, Fin.tail]

theorem mulFirst_tmul_mulFirst (m : ℕ) (d d' : D) (x : ⨂[k]^(m + 1) D) :
    mulFirst m (d ⊗ₜ mulFirst m (d' ⊗ₜ x)) = mulFirst m ((d * d') ⊗ₜ x) := by
  obtain ⟨x, rfl⟩ := (cons m).surjective x
  induction x with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul e y => simp [mul_assoc]

/-- The differential of the bar complex squares to zero. -/
theorem barDiff_barDiff (m : ℕ) (x : ⨂[k]^(m + 2) D) : barDiff m (barDiff (m + 1) x) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    suffices h : barDiff (m + 1) ∘ₗ barDiff (m + 2) = (0 : ⨂[k]^(m + 3) D →ₗ[k] _) from
      congrArg (fun f ↦ f x) h
    refine hom_ext_cons fun d y ↦ ?_
    obtain ⟨y, rfl⟩ := (cons (m + 1)).surjective y
    induction y with
    | add y y' h h' => simp only [map_add, TensorProduct.tmul_add, h, h', LinearMap.zero_apply]
    | tmul d' y =>
      have h := ih (cons (m + 1) (d' ⊗ₜ y))
      rw [LinearMap.comp_apply, barDiff_succ_cons, mulFirst_tmul_cons, map_sub, barDiff_succ_cons,
        barDiff_succ_cons, h, TensorProduct.tmul_zero, map_zero, sub_zero, barDiff_succ_cons,
        TensorProduct.tmul_sub, map_sub, mulFirst_tmul_mulFirst, mulFirst_tmul_cons,
        LinearMap.zero_apply, sub_self]

variable {D' : Type*} [NonUnitalRing D'] [Module k D'] [IsScalarTower k D' D']
  [SMulCommClass k D' D']

/-- The map `D^{⊗m} → D'^{⊗m}` which is induced by a homomorphism `D → D'`. -/
noncomputable def barMap (f : D →ₙₐ[k] D') (m : ℕ) : ⨂[k]^m D →ₗ[k] ⨂[k]^m D' :=
  PiTensorProduct.map fun _ ↦ f.toLinearMap

omit [IsScalarTower k D D] [SMulCommClass k D D] [IsScalarTower k D' D'] [SMulCommClass k D' D'] in
theorem barMap_tprod (f : D →ₙₐ[k] D') (m : ℕ) (x : Fin m → D) :
    barMap f m (tprod k x) = tprod k fun i ↦ f (x i) :=
  map_tprod _ _

omit [IsScalarTower k D D] [SMulCommClass k D D] [IsScalarTower k D' D'] [SMulCommClass k D' D'] in
theorem barMap_cons (f : D →ₙₐ[k] D') (m : ℕ) (d : D) (y : ⨂[k]^m D) :
    barMap f (m + 1) (cons m (d ⊗ₜ y)) = cons m (f d ⊗ₜ barMap f m y) :=
  map_cons _ m d y

theorem barMap_mulFirst (f : D →ₙₐ[k] D') (m : ℕ) (d : D) (x : ⨂[k]^(m + 1) D) :
    barMap f (m + 1) (mulFirst m (d ⊗ₜ x)) = mulFirst m (f d ⊗ₜ barMap f (m + 1) x) := by
  obtain ⟨x, rfl⟩ := (cons m).surjective x
  induction x with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul e y => rw [mulFirst_tmul_cons, barMap_cons, barMap_cons, mulFirst_tmul_cons, map_mul]

/-- The maps `barMap` commute with the differentials. -/
theorem barMap_barDiff (f : D →ₙₐ[k] D') (m : ℕ) (x : ⨂[k]^(m + 1) D) :
    barMap f m (barDiff m x) = barDiff m (barMap f (m + 1) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    suffices h : barMap f (m + 1) ∘ₗ barDiff (m + 1) = barDiff (m + 1) ∘ₗ barMap f (m + 2) from
      congrArg (fun g ↦ g x) h
    refine hom_ext_cons fun d y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, barDiff_succ_cons, map_sub, barMap_mulFirst,
      barMap_cons, ih, barMap_cons, barDiff_succ_cons]

end Differential

section Complex

variable (k : Type u) [CommRing k] (D : Type v) [NonUnitalRing D] [Module k D]
  [IsScalarTower k D D] [SMulCommClass k D D]

/-- The modules of the bar complex: `D^{⊗m}` in degree `m ≥ 1` and zero in degree `0`. -/
noncomputable def barModule : ℕ → ModuleCat.{max u v} k
  | 0 => .of k PUnit
  | m + 1 => .of k (⨂[k]^(m + 1) D)

/-- The differentials of the bar complex. -/
noncomputable def barModuleDiff : (m : ℕ) → barModule k D (m + 1) ⟶ barModule k D m
  | 0 => 0
  | m + 1 => ModuleCat.ofHom (barDiff (m + 1))

/-- The bar complex of `D` over `k`, with `D^{⊗m}` in degree `m ≥ 1` and zero in degree `0`. -/
noncomputable def barComplex : ChainComplex (ModuleCat.{max u v} k) ℕ :=
  .of (barModule k D) (barModuleDiff k D) fun
    | 0 => Limits.comp_zero
    | m + 1 => ModuleCat.hom_ext (LinearMap.ext (barDiff_barDiff (m + 1)))

/-- An algebra `D`, possibly without unit, is H-unital over `k` if its bar complex is acyclic. -/
def IsHUnital : Prop := (barComplex k D).Acyclic

variable {k D}

theorem barComplex_d_zero : (barComplex k D).d 1 0 = 0 :=
  ChainComplex.of_d (barModule k D) (barModuleDiff k D) 0

theorem barComplex_d (m : ℕ) :
    (barComplex k D).d (m + 2) (m + 1) = ModuleCat.ofHom (barDiff (m + 1)) :=
  ChainComplex.of_d (barModule k D) (barModuleDiff k D) (m + 1)

theorem exactAt_barComplex_zero : (barComplex k D).ExactAt 0 :=
  .of_isZero (ModuleCat.isZero_of_subsingleton (.of k PUnit))

theorem barComplex_d_apply (m : ℕ) (w : ⨂[k]^(m + 2) D) :
    (barComplex k D).d (m + 2) (m + 1) w = barDiff (m + 1) w := by
  rw [barComplex_d]
  rfl

theorem barComplex_d_apply_eq_zero_iff (m : ℕ) (z : ⨂[k]^(m + 1) D) :
    (barComplex k D).d (m + 1) m z = 0 ↔ barDiff m z = 0 := by
  cases m with
  | zero => exact iff_of_true (by rw [barComplex_d_zero]; rfl) rfl
  | succ m => rw [barComplex_d]; rfl

/-- Exactness of the bar complex in degree `m + 1` in terms of elements. -/
theorem exactAt_barComplex_succ_iff (m : ℕ) : (barComplex k D).ExactAt (m + 1) ↔
    ∀ z : ⨂[k]^(m + 1) D, barDiff m z = 0 → ∃ w : ⨂[k]^(m + 2) D, barDiff (m + 1) w = z := by
  rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  exact forall_congr' fun z ↦ imp_congr (barComplex_d_apply_eq_zero_iff m z)
    (exists_congr fun w ↦ Eq.congr_left (barComplex_d_apply m w))

/-- H-unitality in terms of elements: every cycle in `D^{⊗(m+1)}` is a boundary. In particular
(`m = 0`) every element of `D` is a sum of products. -/
theorem isHUnital_iff : IsHUnital k D ↔ ∀ (m : ℕ) (z : ⨂[k]^(m + 1) D), barDiff m z = 0 →
    ∃ w : ⨂[k]^(m + 2) D, barDiff (m + 1) w = z := by
  refine ⟨fun h m ↦ (exactAt_barComplex_succ_iff m).1 (h _), fun h m ↦ ?_⟩
  cases m with
  | zero => exact exactAt_barComplex_zero
  | succ m => exact (exactAt_barComplex_succ_iff m).2 (h m)

variable {D' : Type v} [NonUnitalRing D'] [Module k D'] [IsScalarTower k D' D']
  [SMulCommClass k D' D']

/-- The map of bar complexes which is induced by a homomorphism `f` of algebras. In positive degrees
it is `barMap f`, see `barComplexMap_f`. -/
noncomputable def barComplexMap (f : D →ₙₐ[k] D') : barComplex k D ⟶ barComplex k D' :=
  ChainComplex.ofHom (fun
    | 0 => 0
    | m + 1 => ModuleCat.ofHom (barMap f (m + 1))) fun
    | 0 => (congrArg _ barComplex_d_zero).trans (Limits.comp_zero.trans
      ((congrArg (· ≫ _) barComplex_d_zero).trans Limits.zero_comp).symm)
    | m + 1 => (congrArg _ (barComplex_d m)).trans ((ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (barMap_barDiff f (m + 1) x).symm)).trans (congrArg (· ≫ _) (barComplex_d m)).symm)

theorem barComplexMap_f (f : D →ₙₐ[k] D') (m : ℕ) :
    (barComplexMap f).f (m + 1) = ModuleCat.ofHom (barMap f (m + 1)) := rfl

end Complex

end HUnital
