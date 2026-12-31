module

public import HUnital.ModuleComplex

/-!
# H-unitary modules and ideals

Let `0 → J → E → Q → 0` be an extension of algebras over a field with an H-unital ideal `J`. This
file contains the two steps of the proof of bar excision, see `HUnital.Excision`. Both are
inductions on the degree for all right modules at once.

1. Let `N` be a right module over `E`. If `N` is H-unitary over `J`, then it is H-unitary over `E`
  (`IsHUnitary.of_restrictAction`). The induction passes from `N` to the kernel of `N ⊗ J → N`. In
  particular the right module `J` over `E` is H-unitary.
2. Let `N` be a right module over `Q`. A cycle in `N ⊗ E^{⊗m}` whose image in `N ⊗ Q^{⊗m}` is zero
  is the boundary of an element whose image is zero (`exists_modDiff_eq_of_map_eq_zero`). The
  induction passes from `N` to `N ⊗ Q` with the action `(x ⊗ q) q' = x ⊗ q q' - x q ⊗ q'`. This
  module is isomorphic to the kernel of `N ⊗ (k ⊕ Q) → N`.
-/

@[expose] public section

open PiTensorProduct
open scoped TensorProduct

namespace HUnital

universe u v w

section Ideal

variable {k : Type u} [Field k] {J E Q : Type v} [NonUnitalRing J] [Module k J]
  [IsScalarTower k J J] [SMulCommClass k J J] [NonUnitalRing E] [Module k E] [IsScalarTower k E E]
  [SMulCommClass k E E] [NonUnitalRing Q] [Module k Q] [IsScalarTower k Q Q] [SMulCommClass k Q Q]

section General

variable {N : Type w} [AddCommGroup N] [Module k N]

/-- The restriction of a right action of `E` to an action of `J` along `i : J → E`. -/
noncomputable def restrictAction (i : J →ₙₐ[k] E) (a : N ⊗[k] E →ₗ[k] N) : N ⊗[k] J →ₗ[k] N :=
  a ∘ₗ i.toLinearMap.lTensor N

omit [IsScalarTower k J J] [SMulCommClass k J J] [IsScalarTower k E E] [SMulCommClass k E E] in
@[simp]
theorem restrictAction_tmul (i : J →ₙₐ[k] E) (a : N ⊗[k] E →ₗ[k] N) (x : N) (j : J) :
    restrictAction i a (x ⊗ₜ j) = a (x ⊗ₜ i j) := rfl

omit [IsScalarTower k J J] [SMulCommClass k J J] [IsScalarTower k E E] [SMulCommClass k E E] in
theorem IsRightAction.restrict (i : J →ₙₐ[k] E) {a : N ⊗[k] E →ₗ[k] N}
    (ha : IsRightAction a) : IsRightAction (restrictAction i a) := fun x j j' ↦ by
  simp only [restrictAction_tmul, ha x, map_mul]

/-- The map `(N ⊗ J) ⊗ E^{⊗m} → N ⊗ E^{⊗(m+1)}`, `(x ⊗ j) ⊗ y ↦ x ⊗ i j ⊗ y`. -/
noncomputable def idealIncl (i : J →ₙₐ[k] E) (N : Type w) [AddCommGroup N] [Module k N] (m : ℕ) :
    (N ⊗[k] J) ⊗[k] ⨂[k]^m E →ₗ[k] N ⊗[k] ⨂[k]^(m + 1) E :=
  ((cons m).toLinearMap ∘ₗ i.toLinearMap.rTensor _).lTensor N ∘ₗ
    (TensorProduct.assoc k N J _).toLinearMap

omit [IsScalarTower k J J] [SMulCommClass k J J] [IsScalarTower k E E] [SMulCommClass k E E] in
@[simp]
theorem idealIncl_tmul (i : J →ₙₐ[k] E) (m : ℕ) (x : N) (j : J) (y : ⨂[k]^m E) :
    idealIncl i N m ((x ⊗ₜ j) ⊗ₜ y) = x ⊗ₜ cons m (i j ⊗ₜ y) := rfl

omit [IsScalarTower k J J] [SMulCommClass k J J] [IsScalarTower k E E] [SMulCommClass k E E] in
theorem idealIncl_injective {i : J →ₙₐ[k] E} (hi : Function.Injective i) (m : ℕ) :
    Function.Injective (idealIncl i N m) := by
  refine (Module.Flat.lTensor_preserves_injective_linearMap (M := N) _ ?_).comp
    (TensorProduct.assoc k N J _).injective
  exact (cons m).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := ⨂[k]^m E) i.toLinearMap hi)

omit [IsScalarTower k J J] [SMulCommClass k J J] in
theorem modDiff_idealIncl_zero (i : J →ₙₐ[k] E) (a : N ⊗[k] E →ₗ[k] N)
    (u : (N ⊗[k] J) ⊗[k] ⨂[k]^0 E) :
    modDiff a 0 (idealIncl i N 0 u) = (restrictAction i a).rTensor _ u := by
  suffices h : modDiff a 0 ∘ₗ idealIncl i N 0 = (restrictAction i a).rTensor _ from
    congrArg (fun f ↦ f u) h
  refine TensorProduct.ext' fun t y ↦ ?_
  induction t with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x j =>
    rw [LinearMap.comp_apply, idealIncl_tmul, modDiff_tmul_cons, barDiff_zero, LinearMap.zero_apply,
      TensorProduct.tmul_zero, sub_zero, LinearMap.rTensor_tmul, restrictAction_tmul]

omit [IsScalarTower k J J] [SMulCommClass k J J] in
/-- The differential on the image of `(N ⊗ J) ⊗ E^{⊗(m+1)}`. Here `r` satisfies
`i (r (j ⊗ e)) = i j * e`. If `i` is injective, then `r` is the right action of `E` on the right
ideal `J`. -/
theorem modDiff_idealIncl_succ {i : J →ₙₐ[k] E} {r : J ⊗[k] E →ₗ[k] J}
    (hr : ∀ j e, i (r (j ⊗ₜ e)) = i j * e) (a : N ⊗[k] E →ₗ[k] N) (m : ℕ)
    (u : (N ⊗[k] J) ⊗[k] ⨂[k]^(m + 1) E) :
    modDiff a (m + 1) (idealIncl i N (m + 1) u) =
      (restrictAction i a).rTensor _ u - idealIncl i N m (modDiff (tensorAction N r) m u) := by
  suffices h : modDiff a (m + 1) ∘ₗ idealIncl i N (m + 1) =
      (restrictAction i a).rTensor _ - idealIncl i N m ∘ₗ modDiff (tensorAction N r) m from
    congrArg (fun f ↦ f u) h
  refine hom_ext_tmul_cons fun t e y ↦ ?_
  induction t with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x j =>
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, idealIncl_tmul, modDiff_tmul_cons,
      LinearMap.rTensor_tmul, restrictAction_tmul, tensorAction_tmul, map_sub, hr,
      barDiff_succ_cons, mulFirst_tmul_cons, TensorProduct.tmul_sub]

/-- The map `N ⊗ E^{⊗(m+1)} → (N ⊗ Q) ⊗ E^{⊗m}`, `x ⊗ e ⊗ y ↦ (x ⊗ q e) ⊗ y`. -/
noncomputable def quotMap (q : E →ₙₐ[k] Q) (N : Type w) [AddCommGroup N] [Module k N] (m : ℕ) :
    N ⊗[k] ⨂[k]^(m + 1) E →ₗ[k] (N ⊗[k] Q) ⊗[k] ⨂[k]^m E :=
  (TensorProduct.assoc k N Q _).symm.toLinearMap ∘ₗ
    (q.toLinearMap.rTensor _).lTensor N ∘ₗ (cons m).symm.toLinearMap.lTensor N

omit [IsScalarTower k E E] [SMulCommClass k E E] [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
@[simp]
theorem quotMap_tmul_cons (q : E →ₙₐ[k] Q) (m : ℕ) (x : N) (e : E) (y : ⨂[k]^m E) :
    quotMap q N m (x ⊗ₜ cons m (e ⊗ₜ y)) = (x ⊗ₜ q e) ⊗ₜ y := by
  simp [quotMap]

omit [IsScalarTower k E E] [SMulCommClass k E E] [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
theorem quotMap_surjective {q : E →ₙₐ[k] Q} (hq : Function.Surjective q) (m : ℕ) :
    Function.Surjective (quotMap q N m) :=
  (TensorProduct.assoc k N Q _).symm.surjective.comp
    ((LinearMap.lTensor_surjective N (LinearMap.rTensor_surjective _ hq)).comp
      (LinearMap.lTensor_surjective N (cons m).symm.surjective))

omit [IsScalarTower k E E] [SMulCommClass k E E] [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
theorem quotMap_injective {q : E →ₙₐ[k] Q} (hq : Function.Injective q) (m : ℕ) :
    Function.Injective (quotMap q N m) := by
  refine (TensorProduct.assoc k N Q _).symm.injective.comp (Function.Injective.comp
    (g := (q.toLinearMap.rTensor _).lTensor N) ?_ ((cons m).symm.lTensor N).injective)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := N) _
    (Module.Flat.rTensor_preserves_injective_linearMap (M := ⨂[k]^m E) q.toLinearMap hq)

omit [IsScalarTower k J J] [SMulCommClass k J J] [IsScalarTower k E E] [SMulCommClass k E E]
  [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
/-- The kernel of `N ⊗ E^{⊗(m+1)} → (N ⊗ Q) ⊗ E^{⊗m}` is the image of `(N ⊗ J) ⊗ E^{⊗m}`. -/
theorem exact_idealIncl_quotMap {i : J →ₙₐ[k] E} {q : E →ₙₐ[k] Q} (hiq : Function.Exact i q)
    (hq : Function.Surjective q) (m : ℕ) : Function.Exact (idealIncl i N m) (quotMap q N m) := by
  have h : Function.Exact ((i.toLinearMap.rTensor (⨂[k]^m E)).lTensor N)
      ((q.toLinearMap.rTensor (⨂[k]^m E)).lTensor N) :=
    lTensor_exact N (rTensor_exact (⨂[k]^m E) (f := i.toLinearMap) (g := q.toLinearMap) hiq hq)
      (LinearMap.rTensor_surjective _ hq)
  intro z
  obtain ⟨z, rfl⟩ := ((cons m).lTensor N).surjective z
  have h₁ : quotMap q N m ((cons m).lTensor N z) = (TensorProduct.assoc k N Q _).symm
      ((q.toLinearMap.rTensor (⨂[k]^m E)).lTensor N z) := by
    simp only [quotMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    congr 2
    exact ((cons m).lTensor N).symm_apply_apply z
  rw [h₁, LinearEquiv.map_eq_zero_iff, h z]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(TensorProduct.assoc k N J _).symm u, ?_⟩
    simp only [idealIncl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.lTensor_comp]
    rfl
  · rintro ⟨u, hu⟩
    refine ⟨TensorProduct.assoc k N J _ u, ((cons m).lTensor N).injective (Eq.trans ?_ hu)⟩
    simp only [idealIncl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_comp]
    rfl

end General

/-! ### The first step -/

section FirstStep

variable {N : Type v} [AddCommGroup N] [Module k N]

/-- Let `J` be an H-unital right ideal of `E`, given by an injective homomorphism `i : J → E` and by
the right action `r` of `E` on `J`. A right module over `E` is H-unitary if it is H-unitary over
`J`. -/
theorem IsHUnitary.of_restrictAction {i : J →ₙₐ[k] E} (hi : Function.Injective i)
    {r : J ⊗[k] E →ₗ[k] J} (hr : ∀ j e, i (r (j ⊗ₜ e)) = i j * e) (hJ : IsHUnital k J)
    {a : N ⊗[k] E →ₗ[k] N} (ha : IsRightAction a) (hN : IsHUnitary (restrictAction i a)) :
    IsHUnitary a := by
  have hr' : IsRightAction r := fun j e e' ↦ hi (by simp only [hr, mul_assoc])
  have hrJ (j j' : J) : r (j ⊗ₜ i j') = j * j' := hi (by rw [hr, map_mul])
  intro m
  induction m generalizing N with
  | zero =>
    intro z _
    obtain ⟨u, rfl⟩ := LinearMap.rTensor_surjective _ hN.surjective z
    exact ⟨idealIncl i N 0 u, modDiff_idealIncl_zero i a u⟩
  | succ m ih =>
    intro z hz
    obtain ⟨u, rfl⟩ := LinearMap.rTensor_surjective _ hN.surjective z
    -- the map `N ⊗ J → N` is compatible with the actions of `E`
    have hnat (t : N ⊗[k] J) (e : E) : restrictAction i a (tensorAction N r (t ⊗ₜ e)) =
        a (restrictAction i a t ⊗ₜ e) := by
      induction t with
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
      | tmul x j => simp only [tensorAction_tmul, restrictAction_tmul, hr, ha x]
    -- its kernel `K` is a right module over `E`
    let K := LinearMap.ker (restrictAction i a)
    let b : K ⊗[k] E →ₗ[k] K := (tensorAction N r ∘ₗ K.subtype.rTensor E).codRestrict K fun t ↦ by
      induction t with
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
      | tmul x e =>
        refine (hnat x e).trans ?_
        rw [LinearMap.mem_ker.1 x.2, TensorProduct.zero_tmul, map_zero]
    have hb (x : K) (e : E) : K.subtype (b (x ⊗ₜ e)) = tensorAction N r (K.subtype x ⊗ₜ e) := rfl
    have hb' : IsRightAction b := fun x e e' ↦ K.injective_subtype (by
      rw [hb, hb, hb, hr'.tensor N])
    have hexact (M : Type _) [AddCommGroup M] [Module k M] :
        Function.Exact (K.subtype.rTensor M) ((restrictAction i a).rTensor M) :=
      rTensor_exact M (LinearMap.exact_subtype_ker_map _) hN.surjective
    have hinj (M : Type _) [AddCommGroup M] [Module k M] :
        Function.Injective (K.subtype.rTensor M) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ K.injective_subtype
    -- it is H-unitary over `J`
    have hK : IsHUnitary (restrictAction i b) := by
      refine IsExact.of_exact (Y := fun m ↦ (N ⊗[k] J) ⊗[k] ⨂[k]^m J) (Z := fun m ↦ N ⊗[k] ⨂[k]^m J)
        (d' := modDiff (tensorAction N (LinearMap.mul' k J))) (d'' := modDiff (restrictAction i a))
        (f := fun m ↦ K.subtype.rTensor _) (g := fun m ↦ (restrictAction i a).rTensor _)
        (fun m x ↦ rTensor_modDiff (fun x j ↦ ?_) m x)
        (fun m y ↦ rTensor_modDiff (fun t j ↦ ?_) m y)
        (fun m ↦ hinj _) (fun m ↦ hexact _) (fun m ↦ LinearMap.rTensor_surjective _ hN.surjective)
        (modDiff_modDiff (isRightAction_mul'.tensor N))
        ((isHUnital_iff_isHUnitary.1 hJ).tensor N isRightAction_mul') hN
      · rw [restrictAction_tmul, hb]
        generalize K.subtype x = t
        induction t with
        | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
        | tmul x j' => rw [tensorAction_tmul, tensorAction_tmul, hrJ, LinearMap.mul'_apply]
      · rw [restrictAction_tmul, ← hnat]
        congr 1
        induction t with
        | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
        | tmul x j' => rw [tensorAction_tmul, tensorAction_tmul, hrJ, LinearMap.mul'_apply]
    -- the differential of `u` comes from a cycle of the complex of `K`
    obtain ⟨y, hy⟩ := (hexact _ (modDiff (tensorAction N r) m u)).1
      ((rTensor_modDiff hnat m u).trans hz)
    have hy' : IsModCycle b m y := by
      refine IsCycle.of_map (Y := fun m ↦ (N ⊗[k] J) ⊗[k] ⨂[k]^m E)
        (d' := modDiff (tensorAction N r)) (f := fun m ↦ K.subtype.rTensor _)
        (fun m z ↦ rTensor_modDiff hb m z) (fun m ↦ hinj _) ?_
      rw [hy]
      exact isCycle_apply (X := fun m ↦ (N ⊗[k] J) ⊗[k] ⨂[k]^m E)
        (modDiff_modDiff (hr'.tensor N)) m u
    obtain ⟨t, ht⟩ := ih hb' hK y hy'
    refine ⟨idealIncl i N (m + 1) (u - K.subtype.rTensor _ t), ?_⟩
    rw [modDiff_idealIncl_succ hr, map_sub, map_sub, ← rTensor_modDiff hb, ht, hy, sub_self,
      map_zero, sub_zero, (hexact _).apply_apply_eq_zero, sub_zero]

/-- An H-unital right ideal `J` of `E` is H-unitary as a right module over `E`. -/
theorem IsHUnital.isHUnitary_ideal {i : J →ₙₐ[k] E} (hi : Function.Injective i)
    {r : J ⊗[k] E →ₗ[k] J} (hr : ∀ j e, i (r (j ⊗ₜ e)) = i j * e) (hJ : IsHUnital k J) :
    IsHUnitary r := by
  refine .of_restrictAction hi hr hJ (fun j e e' ↦ hi (by simp only [hr, mul_assoc])) ?_
  have : restrictAction i r = LinearMap.mul' k J :=
    TensorProduct.ext' fun j j' ↦ hi (by
      rw [restrictAction_tmul, hr, LinearMap.mul'_apply, map_mul])
  rw [this]
  exact isHUnital_iff_isHUnitary.1 hJ

end FirstStep

/-! ### The second step -/

section SecondStep

variable {N : Type (max u v)} [AddCommGroup N] [Module k N]

/-- The map `(x ⊗ q) ⊗ q' ↦ x ⊗ q q' - x q ⊗ q'`, where `x q` stands for `a (x ⊗ q)`. If `a` is a
right action on `N`, then this is a right action on `N ⊗ Q`, see `IsRightAction.syzygy`. The module
`N ⊗ Q` is then isomorphic to the kernel of `N ⊗ (k ⊕ Q) → N`, by the map `t ↦ (-a t, t)`. This
explains the formula and is not used in the proofs. -/
noncomputable def syzygyAction (a : N ⊗[k] Q →ₗ[k] N) : (N ⊗[k] Q) ⊗[k] Q →ₗ[k] N ⊗[k] Q :=
  tensorAction N (LinearMap.mul' k Q) - a.rTensor Q

theorem syzygyAction_tmul (a : N ⊗[k] Q →ₗ[k] N) (x : N) (q q' : Q) :
    syzygyAction a ((x ⊗ₜ q) ⊗ₜ q') = x ⊗ₜ (q * q') - a (x ⊗ₜ q) ⊗ₜ q' := rfl

theorem IsRightAction.syzygy {a : N ⊗[k] Q →ₗ[k] N} (ha : IsRightAction a) :
    IsRightAction (syzygyAction a) := fun t q q' ↦ by
  induction t with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x p =>
    rw [syzygyAction_tmul, syzygyAction_tmul, TensorProduct.sub_tmul, map_sub, syzygyAction_tmul,
      syzygyAction_tmul, ha x, mul_assoc]
    abel

/-- The first letter of the complex of `N` can be moved to the module, with the action
`syzygyAction`. This changes the sign of the differential. -/
theorem quotMap_modDiff (q : E →ₙₐ[k] Q) (a : N ⊗[k] Q →ₗ[k] N) (m : ℕ)
    (z : N ⊗[k] ⨂[k]^(m + 2) E) :
    quotMap q N m (modDiff (restrictAction q a) (m + 1) z) =
      -modDiff (restrictAction q (syzygyAction a)) m (quotMap q N (m + 1) z) := by
  suffices h : quotMap q N m ∘ₗ modDiff (restrictAction q a) (m + 1) =
      -modDiff (restrictAction q (syzygyAction a)) m ∘ₗ quotMap q N (m + 1) from
    congrArg (fun f ↦ f z) h
  refine hom_ext_tmul_cons fun x e y ↦ ?_
  obtain ⟨y, rfl⟩ := (cons m).surjective y
  induction y with
  | add y y' h h' => simp only [map_add, TensorProduct.tmul_add, h, h']
  | tmul e' y =>
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, modDiff_tmul_cons, quotMap_tmul_cons,
      barDiff_succ_cons, mulFirst_tmul_cons, TensorProduct.tmul_sub, map_sub, restrictAction_tmul,
      syzygyAction_tmul, TensorProduct.sub_tmul, map_mul]
    abel

omit [IsScalarTower k E E] [SMulCommClass k E E] [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
theorem barMap_quotMap (q : E →ₙₐ[k] Q) (m : ℕ) (z : N ⊗[k] ⨂[k]^(m + 1) E) :
    (barMap q m).lTensor (N ⊗[k] Q) (quotMap q N m z) =
      quotMap (NonUnitalAlgHom.id k Q) N m ((barMap q (m + 1)).lTensor N z) := by
  suffices h : (barMap q m).lTensor (N ⊗[k] Q) ∘ₗ quotMap q N m =
      quotMap (NonUnitalAlgHom.id k Q) N m ∘ₗ (barMap q (m + 1)).lTensor N from
    congrArg (fun f ↦ f z) h
  refine hom_ext_tmul_cons fun x e y ↦ ?_
  simp only [LinearMap.comp_apply, quotMap_tmul_cons, LinearMap.lTensor_tmul, barMap_cons]
  rfl

omit [IsScalarTower k E E] [SMulCommClass k E E] [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
theorem barMap_zero_injective (q : E →ₙₐ[k] Q) : Function.Injective (barMap q 0) := by
  have h (y : ⨂[k]^0 E) : PiTensorProduct.isEmptyEquiv (Fin 0) (barMap q 0 y) =
      PiTensorProduct.isEmptyEquiv (Fin 0) y := by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [map_smul, barMap_tprod, map_smul, map_smul, isEmptyEquiv_apply_tprod,
        isEmptyEquiv_apply_tprod]
    | add y y' h h' => simp only [map_add, h, h']
  intro y y' hyy'
  exact (PiTensorProduct.isEmptyEquiv (Fin 0)).injective (by rw [← h, hyy', h])

/-- Let `0 → J → E → Q → 0` be an extension with an H-unital ideal `J`, and let `N` be a right
module over `Q`. A cycle in `N ⊗ E^{⊗m}` whose image in `N ⊗ Q^{⊗m}` is zero is the boundary of an
element whose image is zero. -/
theorem exists_modDiff_eq_of_map_eq_zero {i : J →ₙₐ[k] E} {q : E →ₙₐ[k] Q}
    (hi : Function.Injective i) (hiq : Function.Exact i q) (hq : Function.Surjective q)
    {r : J ⊗[k] E →ₗ[k] J} (hr : ∀ j e, i (r (j ⊗ₜ e)) = i j * e) (hJ : IsHUnital k J)
    {a : N ⊗[k] Q →ₗ[k] N} (ha : IsRightAction a) (m : ℕ) (z : N ⊗[k] ⨂[k]^m E)
    (hz : IsModCycle (restrictAction q a) m z) (hqz : (barMap q m).lTensor N z = 0) :
    ∃ w, modDiff (restrictAction q a) m w = z ∧ (barMap q (m + 1)).lTensor N w = 0 := by
  have hrJ : IsHUnitary r := hJ.isHUnitary_ideal hi hr
  have hr' : IsRightAction r := fun j e e' ↦ hi (by simp only [hr, mul_assoc])
  induction m generalizing N with
  | zero =>
    have : z = 0 := Module.Flat.lTensor_preserves_injective_linearMap (M := N) _
      (barMap_zero_injective q) (hqz.trans (map_zero _).symm)
    exact ⟨0, by rw [this, map_zero], map_zero _⟩
  | succ m ih =>
    -- the image of `z` in `(N ⊗ Q) ⊗ E^{⊗m}` is a boundary by induction
    have h₁ : IsModCycle (restrictAction q (syzygyAction a)) m (quotMap q N m z) := by
      cases m with
      | zero => exact trivial
      | succ m =>
        refine neg_eq_zero.1 ((quotMap_modDiff q a m z).symm.trans ?_)
        exact (congrArg _ hz).trans (map_zero _)
    obtain ⟨w, hw, hqw⟩ := ih ha.syzygy (quotMap q N m z) h₁
      (by rw [barMap_quotMap, hqz, map_zero])
    obtain ⟨w, rfl⟩ := quotMap_surjective hq (m + 1) w
    have hqw' : (barMap q (m + 2)).lTensor N w = 0 := by
      refine quotMap_injective (q := NonUnitalAlgHom.id k Q) Function.injective_id (m + 1) ?_
      rw [← barMap_quotMap, hqw, map_zero]
    -- so up to a boundary `z` comes from `(N ⊗ J) ⊗ E^{⊗m}`
    obtain ⟨u, hu⟩ := (exact_idealIncl_quotMap hiq hq m
      (z + modDiff (restrictAction q a) (m + 1) w)).1 (by
        rw [map_add, quotMap_modDiff, hw, add_neg_cancel])
    have h₀ : restrictAction i (restrictAction q a) = 0 := by
      refine TensorProduct.ext' fun x j ↦ ?_
      rw [restrictAction_tmul, restrictAction_tmul, hiq.apply_apply_eq_zero,
        TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
    have hu' : IsModCycle (tensorAction N r) m u := by
      cases m with
      | zero => exact trivial
      | succ m =>
        refine idealIncl_injective hi m ?_
        have h := modDiff_idealIncl_succ hr (restrictAction q a) m u
        rw [hu, map_add, modDiff_modDiff (ha.restrict q), add_zero, h₀, LinearMap.rTensor_zero,
          LinearMap.zero_apply, zero_sub] at h
        rw [map_zero]
        exact neg_eq_zero.1 (h.symm.trans hz)
    -- this part is a boundary because `N ⊗ J` is H-unitary over `E`
    obtain ⟨u', hu'⟩ := hrJ.tensor N hr' m u hu'
    refine ⟨-(w + idealIncl i N (m + 1) u'), ?_, ?_⟩
    · rw [map_neg, map_add, modDiff_idealIncl_succ hr, h₀, LinearMap.rTensor_zero,
        LinearMap.zero_apply, zero_sub, hu', hu]
      abel
    · have h₂ : (barMap q (m + 2)).lTensor N ∘ₗ idealIncl i N (m + 1) = 0 := by
        refine TensorProduct.ext' fun t y ↦ ?_
        induction t with
        | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
        | tmul x j =>
          rw [LinearMap.comp_apply, idealIncl_tmul, LinearMap.lTensor_tmul, barMap_cons,
            hiq.apply_apply_eq_zero, TensorProduct.zero_tmul, map_zero, TensorProduct.tmul_zero,
            LinearMap.zero_apply]
      have h₃ := congrArg (fun f ↦ f u') h₂
      rw [LinearMap.comp_apply] at h₃
      rw [map_neg, map_add, hqw', h₃, LinearMap.zero_apply, add_zero, neg_zero]

end SecondStep

end Ideal

end HUnital
