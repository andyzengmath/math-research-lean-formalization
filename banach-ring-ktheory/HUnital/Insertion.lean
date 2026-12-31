module

public import HUnital.ModuleComplex
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Insertion of a first factor

This file proves the first three results of Appendix A of the paper *Finite factorization and
excision for singular foliation algebras*. Let `D` be an algebra over a field, possibly without
unit.

* **Lemma A.1**, label `lem:bar-prescribed-insertion`: let `V` be a subspace of `D` with finitely
  many elements `eᵢ` of `D` and linear maps `θᵢ : V → D` such that `v = ∑ᵢ eᵢ θᵢ(v)`. The insertion
  `H (v ⊗ y) = ∑ᵢ eᵢ ⊗ θᵢ(v) ⊗ y`, see `insertion` and `insertion_tmul_tprod`, satisfies
  `b H z + H b z = z` for all linear combinations `z` of pure tensors `v ⊗ b ⊗ ⋯` with `v, v b ∈ V`
  and `θᵢ(v b) = θᵢ(v) b`. See `barDiff_insertion_add` and, for tensors of length one,
  `barDiff_insertion_zero`.
* **Corollary A.2**, label `cor:finite-domain-hunital`: `D` is H-unital if there are such `eᵢ` and
  `θᵢ` for every cycle (`isHUnital_of_insertion`).
* **Lemma A.3**, label `lem:bar-right-splitting`: `D` is H-unital if every finite subset of `D` lies
  in a right ideal `D₀` with a right `D`-linear map `Φ : D₀ → D ⊗ D` such that `μ (Φ x) = x` for all
  `x ∈ D₀`, where `μ : D ⊗ D → D` is the multiplication (`isHUnital_of_splitting`). The same
  statement is Lemma 2.2 of the papers *Negative algebraic K-theory of smooth kernel algebras* and
  *Coarse stabilization and negative classes for singular foliations*.

A frequent special case of Lemma A.3 is `isHUnital_of_leftFactor`: every finite subset of `D` has a
common left factor `x` such that the multiplication by `x` is injective. In particular, algebras
with unit are H-unital (`isHUnital_of_algebra`). In every H-unital algebra each element is a sum of
products (`IsHUnital.mem_span_mul`).
-/

@[expose] public section

open PiTensorProduct
open scoped TensorProduct

namespace HUnital

variable {k : Type*} [Field k] {D : Type*} [NonUnitalRing D] [Module k D]

section Insertion

variable {ι : Type*} {V : Submodule k D}

/-- The inclusion `V ⊗ D^{⊗m} → D^{⊗(m+1)}` for a subspace `V` of `D`. -/
noncomputable def firstIncl (V : Submodule k D) (m : ℕ) : V ⊗[k] ⨂[k]^m D →ₗ[k] ⨂[k]^(m + 1) D :=
  (cons m).toLinearMap ∘ₗ V.subtype.rTensor _

theorem firstIncl_tmul (m : ℕ) (v : V) (y : ⨂[k]^m D) :
    firstIncl V m (v ⊗ₜ y) = cons m ((v : D) ⊗ₜ y) := rfl

/-- Over a field `V ⊗ D^{⊗m}` is a subspace of `D^{⊗(m+1)}`. -/
theorem firstIncl_injective (V : Submodule k D) (m : ℕ) : Function.Injective (firstIncl V m) :=
  (cons m).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ V.injective_subtype)

/-- The pairs `(v, b)` with `v, v b ∈ V` and `θᵢ(v b) = θᵢ(v) b` for all `i`. -/
def insertionPairs (θ : ι → V →ₗ[k] D) : Set (D × D) :=
  {p | ∃ (h : p.1 ∈ V) (h' : p.1 * p.2 ∈ V), ∀ i, θ i ⟨p.1 * p.2, h'⟩ = θ i ⟨p.1, h⟩ * p.2}

variable [Fintype ι]

/-- The insertion `H : V ⊗ D^{⊗m} → D^{⊗(m+2)}`, `v ⊗ y ↦ ∑ᵢ eᵢ ⊗ θᵢ(v) ⊗ y`. -/
noncomputable def insertion (e : ι → D) (θ : ι → V →ₗ[k] D) (m : ℕ) :
    V ⊗[k] ⨂[k]^m D →ₗ[k] ⨂[k]^(m + 2) D :=
  ∑ i, (cons (m + 1)).toLinearMap ∘ₗ TensorProduct.mk k D _ (e i) ∘ₗ (cons m).toLinearMap ∘ₗ
    (θ i).rTensor _

theorem insertion_tmul (e : ι → D) (θ : ι → V →ₗ[k] D) (m : ℕ) (v : V) (y : ⨂[k]^m D) :
    insertion e θ m (v ⊗ₜ y) = ∑ i, cons (m + 1) (e i ⊗ₜ cons m (θ i v ⊗ₜ y)) := by
  simp [insertion]

/-- The insertion on pure tensors, `v ⊗ a₂ ⊗ ⋯ ↦ ∑ᵢ eᵢ ⊗ θᵢ(v) ⊗ a₂ ⊗ ⋯`. -/
theorem insertion_tmul_tprod (e : ι → D) (θ : ι → V →ₗ[k] D) (m : ℕ) (v : V) (a : Fin m → D) :
    insertion e θ m (v ⊗ₜ tprod k a) =
      ∑ i, tprod k (Fin.cons (e i) (Fin.cons (θ i v) a : Fin (m + 1) → D) : Fin (m + 2) → D) := by
  simp only [insertion_tmul, cons_tmul_tprod]

variable [IsScalarTower k D D] [SMulCommClass k D D] {e : ι → D} {θ : ι → V →ₗ[k] D}

/-- **Lemma A.1** for tensors of length one: if `v = ∑ᵢ eᵢ θᵢ(v)` for all `v ∈ V`, then `b H z = z`
for all `z ∈ V`. -/
theorem barDiff_insertion_zero (hθ : ∀ v : V, ∑ i, e i * θ i v = v) (u : V ⊗[k] ⨂[k]^0 D) :
    barDiff 1 (insertion e θ 0 u) = firstIncl V 0 u := by
  induction u with
  | add u u' h h' => simp only [map_add, h, h']
  | tmul v y =>
    simp only [insertion_tmul, map_sum, barDiff_succ_cons, mulFirst_tmul_cons, barDiff_zero,
      LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero, sub_zero]
    rw [← map_sum, ← TensorProduct.sum_tmul, hθ, firstIncl_tmul]

/-- **Lemma A.1**: let `v = ∑ᵢ eᵢ θᵢ(v)` for all `v ∈ V`, and let `z` be a linear combination of
pure tensors whose first two factors form a pair in `insertionPairs θ`. Then `z` and `b z` lie in
the subspaces `V ⊗ D^{⊗(m+1)}` and `V ⊗ D^{⊗m}`, and `b H z + H b z = z`. The elements `u` and `w`
are unique by `firstIncl_injective`. -/
theorem barDiff_insertion_add (hθ : ∀ v : V, ∑ i, e i * θ i v = v) (m : ℕ) {z : ⨂[k]^(m + 2) D}
    (hz : z ∈ Submodule.span k {t | ∃ x : Fin (m + 2) → D, (x 0, x 1) ∈ insertionPairs θ ∧
      tprod k x = t}) :
    ∃ (u : V ⊗[k] ⨂[k]^(m + 1) D) (w : V ⊗[k] ⨂[k]^m D), firstIncl V (m + 1) u = z ∧
      firstIncl V m w = barDiff (m + 1) z ∧
      barDiff (m + 2) (insertion e θ (m + 1) u) + insertion e θ m w = z := by
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, 0, map_zero _, by simp only [map_zero], by simp only [map_zero, add_zero]⟩
  | add z z' _ _ h h' =>
    obtain ⟨u, w, hu, hw, h⟩ := h
    obtain ⟨u', w', hu', hw', h'⟩ := h'
    refine ⟨u + u', w + w', by rw [map_add, hu, hu'], by rw [map_add, map_add, hw, hw'], ?_⟩
    rw [map_add, map_add, map_add, add_add_add_comm, h, h']
  | smul c z _ h =>
    obtain ⟨u, w, hu, hw, h⟩ := h
    refine ⟨c • u, c • w, by rw [map_smul, hu], by rw [map_smul, map_smul, hw], ?_⟩
    rw [map_smul, map_smul, map_smul, ← smul_add, h]
  | mem z hz =>
    obtain ⟨x, ⟨h₀, h₁, hx⟩, rfl⟩ := hz
    -- `z = v ⊗ d ⊗ y`
    obtain ⟨y, hy⟩ : ∃ y : ⨂[k]^m D, tprod k (Fin.tail x) = cons m (x 1 ⊗ₜ y) :=
      ⟨_, tprod_eq_cons m (Fin.tail x)⟩
    have hzy : tprod k x = cons (k := k) (m + 1) (x 0 ⊗ₜ cons m (x 1 ⊗ₜ y)) := by
      rw [tprod_eq_cons, hy]
    refine ⟨(⟨x 0, h₀⟩ : V) ⊗ₜ cons m (x 1 ⊗ₜ y), (⟨x 0 * x 1, h₁⟩ : V) ⊗ₜ y -
      (⟨x 0, h₀⟩ : V) ⊗ₜ barDiff m (cons m (x 1 ⊗ₜ y)), ?_, ?_, ?_⟩
    · rw [firstIncl_tmul, hzy]
    · rw [map_sub, firstIncl_tmul, firstIncl_tmul, hzy, barDiff_succ_cons, mulFirst_tmul_cons]
    · rw [map_sub, insertion_tmul, insertion_tmul, insertion_tmul, map_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, hzy]
      have hv : x 0 = ∑ i, e i * θ i ⟨x 0, h₀⟩ := (hθ ⟨x 0, h₀⟩).symm
      conv_rhs => rw [hv, TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [barDiff_succ_cons, mulFirst_tmul_cons, barDiff_succ_cons, mulFirst_tmul_cons,
        TensorProduct.tmul_sub, map_sub, hx i]
      abel

/-- **Corollary A.2**: suppose that every cycle can be written as a linear combination of pure
tensors for which there are a subspace `V` which contains the first factors and, for tensors of
length at least two, the products of the first two factors, and finitely many elements `eᵢ` and
linear maps `θᵢ : V → D` with `v = ∑ᵢ eᵢ θᵢ(v)` which are compatible with these products. Then `D`
is H-unital. -/
theorem isHUnital_of_insertion
    (h : ∀ (m : ℕ) (z : ⨂[k]^(m + 1) D), barDiff m z = 0 →
      ∃ (W : Finset (Fin (m + 1) → D)) (c : (Fin (m + 1) → D) → k) (V : Submodule k D) (n : ℕ)
        (e : Fin n → D) (θ : Fin n → V →ₗ[k] D), ∑ x ∈ W, c x • tprod k x = z ∧
        (∀ v : V, ∑ i, e i * θ i v = v) ∧ (∀ x ∈ W, x 0 ∈ V) ∧
        ∀ x ∈ W, ∀ j : Fin m, (j : ℕ) = 0 → (x 0, x j.succ) ∈ insertionPairs θ) :
    IsHUnital k D := by
  refine isHUnital_iff.2 fun m z hz ↦ ?_
  obtain ⟨W, c, V, n, e, θ, rfl, hθ, hV, hW⟩ := h m z hz
  cases m with
  | zero =>
    refine ⟨insertion e θ 0 (∑ x ∈ W.attach, c x •
      ((⟨x.1 0, hV x x.2⟩ : V) ⊗ₜ tprod k (Fin.tail x.1))), ?_⟩
    rw [barDiff_insertion_zero hθ, map_sum, ← Finset.sum_attach W]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, firstIncl_tmul, ← tprod_eq_cons]
  | succ m =>
    obtain ⟨u, w, -, hw, huw⟩ := barDiff_insertion_add hθ m (z := ∑ x ∈ W, c x • tprod k x)
      (Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨x, hW x hx 0 rfl, rfl⟩))
    have hw₀ : w = 0 := firstIncl_injective V m (by rw [hw, hz, map_zero])
    exact ⟨insertion e θ (m + 1) u, by rwa [hw₀, map_zero, add_zero] at huw⟩

end Insertion

section Splitting

variable [IsScalarTower k D D] [SMulCommClass k D D]

/-- The map `(D ⊗ D) ⊗ D^{⊗m} → D^{⊗(m+2)}`, `(a ⊗ b) ⊗ y ↦ a ⊗ b ⊗ y`. -/
noncomputable def consTwo (m : ℕ) : (D ⊗[k] D) ⊗[k] ⨂[k]^m D →ₗ[k] ⨂[k]^(m + 2) D :=
  (cons (m + 1)).toLinearMap ∘ₗ (cons m).toLinearMap.lTensor D ∘ₗ
    (TensorProduct.assoc k D D _).toLinearMap

omit [IsScalarTower k D D] [SMulCommClass k D D] in
theorem consTwo_tmul (m : ℕ) (a b : D) (y : ⨂[k]^m D) :
    consTwo (k := k) m ((a ⊗ₜ b) ⊗ₜ y) = cons (m + 1) (a ⊗ₜ cons m (b ⊗ₜ y)) := rfl

theorem barDiff_consTwo_zero (t : (D ⊗[k] D) ⊗[k] ⨂[k]^0 D) :
    barDiff 1 (consTwo 0 t) = cons 0 ((LinearMap.mul' k D).rTensor _ t) := by
  suffices h : barDiff 1 ∘ₗ consTwo 0 = (cons 0).toLinearMap ∘ₗ (LinearMap.mul' k D).rTensor _ from
    congrArg (fun f ↦ f t) h
  refine TensorProduct.ext' fun t y ↦ ?_
  induction t with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul a b =>
    rw [LinearMap.comp_apply, consTwo_tmul, barDiff_succ_cons, mulFirst_tmul_cons, barDiff_zero,
      LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero, sub_zero]
    rfl

theorem barDiff_consTwo_succ (m : ℕ) (t : (D ⊗[k] D) ⊗[k] ⨂[k]^(m + 1) D) :
    barDiff (m + 2) (consTwo (m + 1) t) = cons (m + 1) ((LinearMap.mul' k D).rTensor _ t) -
      consTwo m (modDiff (tensorAction D (LinearMap.mul' k D)) m t) := by
  suffices h : barDiff (m + 2) ∘ₗ consTwo (m + 1) =
      (cons (m + 1)).toLinearMap ∘ₗ (LinearMap.mul' k D).rTensor _ -
        consTwo m ∘ₗ modDiff (tensorAction D (LinearMap.mul' k D)) m from congrArg (fun f ↦ f t) h
  refine hom_ext_tmul_cons fun t d y ↦ ?_
  induction t with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul a b =>
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, consTwo_tmul, barDiff_succ_cons (m + 1),
      barDiff_succ_cons m, mulFirst_tmul_cons, modDiff_tmul_cons, tensorAction_tmul, map_sub,
      TensorProduct.tmul_sub, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      LinearEquiv.coe_toLinearMap]

/-- **Lemma A.3**: suppose that every finite subset of `D` lies in a right ideal `D₀` with a right
`D`-linear map `Φ : D₀ → D ⊗ D` such that `μ (Φ x) = x` for the multiplication `μ : D ⊗ D → D`. Then
`D` is H-unital. -/
theorem isHUnital_of_splitting
    (h : ∀ s : Finset D, ∃ (D₀ : Submodule k D) (hD₀ : ∀ x ∈ D₀, ∀ d, x * d ∈ D₀)
      (Φ : D₀ →ₗ[k] D ⊗[k] D), (s : Set D) ⊆ D₀ ∧
      (∀ (x : D₀) (d : D), Φ ⟨x * d, hD₀ x x.2 d⟩ = (LinearMap.mulRight k d).lTensor D (Φ x)) ∧
      ∀ x, LinearMap.mul' k D (Φ x) = x) :
    IsHUnital k D := by
  refine isHUnital_iff.2 fun m z hz ↦ ?_
  -- the first factors of `z` lie in one of the right ideals
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset ((cons m).symm z)
  classical
  obtain ⟨D₀, hD₀, Φ, hs, hΦ, hμ⟩ := h (S.image Prod.fst)
  obtain ⟨z₀, rfl⟩ : ∃ z₀ : D₀ ⊗[k] ⨂[k]^m D, firstIncl D₀ m z₀ = z := by
    refine ⟨∑ i ∈ S.attach, (⟨i.1.1, hs (by simpa using ⟨_, i.2⟩)⟩ : D₀) ⊗ₜ i.1.2, ?_⟩
    rw [firstIncl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← LinearEquiv.eq_symm_apply,
      hS, map_sum, ← S.sum_attach]
    rfl
  have hμ' : (LinearMap.mul' k D).rTensor (⨂[k]^m D) (Φ.rTensor _ z₀) =
      D₀.subtype.rTensor _ z₀ := by
    rw [← LinearMap.rTensor_comp_apply]
    congr 2
    exact LinearMap.ext hμ
  refine ⟨consTwo m (Φ.rTensor _ z₀), ?_⟩
  cases m with
  | zero => rw [barDiff_consTwo_zero, hμ']; rfl
  | succ m =>
    -- the action of `D` on the right ideal
    let r : D₀ ⊗[k] D →ₗ[k] D₀ := (LinearMap.mul' k D ∘ₗ D₀.subtype.rTensor D).codRestrict D₀
      fun t ↦ by
        induction t with
        | add x y hx hy => rw [map_add]; exact add_mem hx hy
        | tmul x d => exact hD₀ x x.2 d
    have h₁ : firstIncl D₀ m (modDiff r m z₀) = barDiff (m + 1) (firstIncl D₀ (m + 1) z₀) := by
      refine Eq.trans ?_ (cons_modDiff_mul' m (D₀.subtype.rTensor _ z₀))
      exact congrArg (cons m) (rTensor_modDiff (f := D₀.subtype) (fun _ _ ↦ rfl) m z₀)
    have h₂ : modDiff r m z₀ = 0 := firstIncl_injective D₀ m (by rw [h₁, hz, map_zero])
    have h₃ (x : D₀) (d : D) :
        Φ (r (x ⊗ₜ d)) = tensorAction D (LinearMap.mul' k D) (Φ x ⊗ₜ d) := by
      refine (hΦ x d).trans ?_
      generalize Φ x = t
      induction t with
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
      | tmul a b => rfl
    rw [barDiff_consTwo_succ, hμ', ← rTensor_modDiff h₃, h₂, map_zero, map_zero, sub_zero]
    rfl

/-- An algebra is H-unital if every finite subset has a common left factor `x` such that the
multiplication by `x` from the left is injective. -/
theorem isHUnital_of_leftFactor (h : ∀ s : Finset D, ∃ x : D, (∀ y, x * y = 0 → y = 0) ∧
    ∀ d ∈ s, ∃ y, x * y = d) : IsHUnital k D := by
  refine isHUnital_of_splitting fun s ↦ ?_
  obtain ⟨x, hx, hs⟩ := h s
  have hinj : Function.Injective (LinearMap.mulLeft k x) := (injective_iff_map_eq_zero _).2 hx
  let e := LinearEquiv.ofInjective (LinearMap.mulLeft k x) hinj
  have he (y d : D) : x * y * d ∈ LinearMap.range (LinearMap.mulLeft k x) :=
    ⟨y * d, (mul_assoc x y d).symm⟩
  refine ⟨LinearMap.range (LinearMap.mulLeft k x), ?_,
    TensorProduct.mk k D D x ∘ₗ e.symm.toLinearMap, fun d hd ↦ hs d hd, fun y d ↦ ?_, fun y ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩ d
    exact he y d
  · obtain ⟨y, rfl⟩ := e.surjective y
    have h₁ : (⟨(e y : D) * d, he y d⟩ : LinearMap.range (LinearMap.mulLeft k x)) = e (y * d) :=
      Subtype.ext (mul_assoc x y d)
    rw [h₁]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      TensorProduct.mk_apply, LinearMap.lTensor_tmul, LinearMap.mulRight_apply]
  · obtain ⟨y, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      TensorProduct.mk_apply, LinearMap.mul'_apply]
    rfl

/-- An algebra with unit is H-unital. -/
theorem isHUnital_of_algebra (A : Type*) [Ring A] [Algebra k A] : IsHUnital k A :=
  isHUnital_of_leftFactor fun _ ↦ ⟨1, fun y hy ↦ by rwa [one_mul] at hy, fun d _ ↦ ⟨d, one_mul d⟩⟩

/-- Every element of an H-unital algebra is a sum of products. -/
theorem IsHUnital.mem_span_mul (h : IsHUnital k D) (d : D) :
    d ∈ Submodule.span k (Set.range fun p : D × D ↦ p.1 * p.2) := by
  obtain ⟨t, rfl⟩ := (isHUnital_iff_isHUnitary.1 h).surjective d
  induction t with
  | add s t hs ht => rw [map_add]; exact add_mem hs ht
  | tmul a b => exact Submodule.subset_span ⟨(a, b), rfl⟩

end Splitting

end HUnital
