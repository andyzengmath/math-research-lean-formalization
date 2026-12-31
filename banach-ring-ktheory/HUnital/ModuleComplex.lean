module

public import HUnital.BarComplex
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic

/-!
# The bar complex with coefficients in a right module

Let `D` be an algebra over `k`, possibly without unit, and let `N` be a right module over `D`, given
by a linear map `a : N ⊗ D → N` with `(x d) d' = x (d d')` (`IsRightAction`). The maps `modDiff a m`
form the complex

`⋯ → N ⊗ D^{⊗2} → N ⊗ D → N → 0`, `x ⊗ d ⊗ y ↦ x d ⊗ y - x ⊗ b (d ⊗ y)`.

The module `N` is called H-unitary if this complex is exact (`IsHUnitary`). For `N = D` with the
multiplication as action, it is the bar complex of `D` with a shift: `D ⊗ D^{⊗m}` is the module
`D^{⊗(m+1)}` in degree `m + 1` of the bar complex. So `D` is H-unital if and only if the right
module `D` is H-unitary, see `isHUnital_iff_isHUnitary`. The file also contains some lemmas on exact
sequences of maps `d m : X (m + 1) → X m`, see `IsExact`.
-/

@[expose] public section

open PiTensorProduct
open scoped TensorProduct

namespace HUnital

section Sequence

variable {k : Type*} [CommRing k] {X Y Z : ℕ → Type*} [∀ m, AddCommGroup (X m)]
  [∀ m, Module k (X m)] [∀ m, AddCommGroup (Y m)] [∀ m, Module k (Y m)] [∀ m, AddCommGroup (Z m)]
  [∀ m, Module k (Z m)] {d : ∀ m, X (m + 1) →ₗ[k] X m} {d' : ∀ m, Y (m + 1) →ₗ[k] Y m}
  {d'' : ∀ m, Z (m + 1) →ₗ[k] Z m}

/-- The cycles of `⋯ → X 2 → X 1 → X 0 → 0`. Every element of `X 0` is a cycle. -/
def IsCycle (d : ∀ m, X (m + 1) →ₗ[k] X m) : (m : ℕ) → X m → Prop
  | 0, _ => True
  | m + 1, z => d m z = 0

/-- The sequence `⋯ → X 2 → X 1 → X 0 → 0` is exact: every cycle is a boundary. The definition does
not say that boundaries are cycles. This is a separate hypothesis where it is needed. -/
def IsExact (d : ∀ m, X (m + 1) →ₗ[k] X m) : Prop :=
  ∀ m z, IsCycle d m z → ∃ w, d m w = z

theorem isCycle_apply (hd : ∀ m x, d m (d (m + 1) x) = 0) (m : ℕ) (x : X (m + 1)) :
    IsCycle d m (d m x) := by
  cases m with
  | zero => exact trivial
  | succ m => exact hd m x

theorem IsCycle.map {f : ∀ m, X m →ₗ[k] Y m} (hf : ∀ m x, f m (d m x) = d' m (f (m + 1) x)) {m : ℕ}
    {z : X m} (hz : IsCycle d m z) : IsCycle d' m (f m z) := by
  cases m with
  | zero => exact trivial
  | succ m => exact (hf m z).symm.trans ((congrArg (f m) hz).trans (map_zero _))

theorem IsCycle.of_map {f : ∀ m, X m →ₗ[k] Y m} (hf : ∀ m x, f m (d m x) = d' m (f (m + 1) x))
    (hinj : ∀ m, Function.Injective (f m)) {m : ℕ} {z : X m} (hz : IsCycle d' m (f m z)) :
    IsCycle d m z := by
  cases m with
  | zero => exact trivial
  | succ m => exact hinj m ((hf m z).trans (Eq.trans hz (map_zero _).symm))

/-- Exactness is invariant under isomorphisms. -/
theorem IsExact.of_equiv (e : ∀ m, X m ≃ₗ[k] Y m) (he : ∀ m x, e m (d m x) = d' m (e (m + 1) x))
    (h : IsExact d') : IsExact d := fun m z hz ↦ by
  obtain ⟨w, hw⟩ := h m (e m z) (.map (f := fun m ↦ (e m).toLinearMap) he hz)
  refine ⟨(e (m + 1)).symm w, (e m).injective ?_⟩
  rw [he, LinearEquiv.apply_symm_apply, hw]

/-- If `0 → X → Y → Z → 0` is an exact sequence of complexes, and `Y` and `Z` are exact, then `X` is
exact. -/
theorem IsExact.of_exact {f : ∀ m, X m →ₗ[k] Y m} {g : ∀ m, Y m →ₗ[k] Z m}
    (hf : ∀ m x, f m (d m x) = d' m (f (m + 1) x)) (hg : ∀ m y, g m (d' m y) = d'' m (g (m + 1) y))
    (hinj : ∀ m, Function.Injective (f m)) (hfg : ∀ m, Function.Exact (f m) (g m))
    (hsurj : ∀ m, Function.Surjective (g m)) (hd' : ∀ m y, d' m (d' (m + 1) y) = 0)
    (hY : IsExact d') (hZ : IsExact d'') : IsExact d := fun m x hx ↦ by
  obtain ⟨y, hy⟩ := hY m (f m x) (hx.map hf)
  obtain ⟨z, hz⟩ := hZ (m + 1) (g (m + 1) y)
    ((hg m y).symm.trans ((congrArg (g m) hy).trans ((hfg m).apply_apply_eq_zero x)))
  obtain ⟨y', rfl⟩ := hsurj (m + 2) z
  obtain ⟨x', hx'⟩ := (hfg (m + 1) (y - d' (m + 1) y')).1 (by rw [map_sub, hg, hz, sub_self])
  exact ⟨x', hinj m (by rw [hf, hx', map_sub, hd', sub_zero, hy])⟩

/-- Exactness is preserved by tensoring with a flat module. -/
theorem IsExact.lTensor (N : Type*) [AddCommGroup N] [Module k N] [Module.Flat k N]
    (hd : ∀ m x, d m (d (m + 1) x) = 0) (h : IsExact d) :
    IsExact (X := fun m ↦ N ⊗[k] X m) fun m ↦ (d m).lTensor N := fun m z hz ↦ by
  cases m with
  | zero => exact LinearMap.lTensor_surjective N (fun x ↦ h 0 x trivial) z
  | succ m =>
    have : Function.Exact (d (m + 1)) (d m) :=
      fun x ↦ ⟨h (m + 1) x, by rintro ⟨w, rfl⟩; exact hd m w⟩
    exact (Module.Flat.lTensor_exact N this z).1 hz

end Sequence

section Module

variable {k : Type*} [CommRing k] {D : Type*} [NonUnitalRing D] [Module k D] {N : Type*}
  [AddCommGroup N] [Module k N]

/-- A linear map `N ⊗ D → N` is a right action of `D` on `N` if `(x d) d' = x (d d')`. -/
def IsRightAction (a : N ⊗[k] D →ₗ[k] N) : Prop :=
  ∀ x d d', a (a (x ⊗ₜ d) ⊗ₜ d') = a (x ⊗ₜ (d * d'))

/-- Two linear maps on `N ⊗ M^{⊗(m+1)}` agree if they agree on all `x ⊗ d ⊗ y`. -/
theorem hom_ext_tmul_cons {M P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {m : ℕ} {f g : N ⊗[k] ⨂[k]^(m + 1) M →ₗ[k] P}
    (h : ∀ x d y, f (x ⊗ₜ cons m (d ⊗ₜ y)) = g (x ⊗ₜ cons m (d ⊗ₜ y))) : f = g :=
  TensorProduct.ext' fun x y ↦ congrArg (fun f ↦ f y)
    (hom_ext_cons (f := f ∘ₗ TensorProduct.mk k N _ x) (g := g ∘ₗ TensorProduct.mk k N _ x) (h x))

variable [IsScalarTower k D D] [SMulCommClass k D D]

/-- The differential `N ⊗ D^{⊗(m+1)} → N ⊗ D^{⊗m}`, `x ⊗ d ⊗ y ↦ x d ⊗ y - x ⊗ b (d ⊗ y)`, for a
right action `a` of `D` on `N`. -/
noncomputable def modDiff (a : N ⊗[k] D →ₗ[k] N) (m : ℕ) :
    N ⊗[k] ⨂[k]^(m + 1) D →ₗ[k] N ⊗[k] ⨂[k]^m D :=
  a.rTensor _ ∘ₗ (TensorProduct.assoc k N D _).symm.toLinearMap ∘ₗ
    (cons m).symm.toLinearMap.lTensor N - (barDiff m).lTensor N

theorem modDiff_tmul_cons (a : N ⊗[k] D →ₗ[k] N) (m : ℕ) (x : N) (d : D) (y : ⨂[k]^m D) :
    modDiff a m (x ⊗ₜ cons m (d ⊗ₜ y)) =
      a (x ⊗ₜ d) ⊗ₜ y - x ⊗ₜ barDiff m (cons m (d ⊗ₜ y)) := by
  simp [modDiff]

/-- The differential squares to zero. -/
theorem modDiff_modDiff {a : N ⊗[k] D →ₗ[k] N} (ha : IsRightAction a) (m : ℕ)
    (z : N ⊗[k] ⨂[k]^(m + 2) D) : modDiff a m (modDiff a (m + 1) z) = 0 := by
  suffices h : modDiff a m ∘ₗ modDiff a (m + 1) = 0 from congrArg (fun f ↦ f z) h
  refine hom_ext_tmul_cons fun x d y ↦ ?_
  have h (x : N) (d : D) (y : ⨂[k]^m D) : a (x ⊗ₜ d) ⊗ₜ y =
      modDiff a m (x ⊗ₜ cons m (d ⊗ₜ y)) + x ⊗ₜ barDiff m (cons m (d ⊗ₜ y)) := by
    rw [modDiff_tmul_cons, sub_add_cancel]
  obtain ⟨y, rfl⟩ := (cons m).surjective y
  induction y with
  | add y y' h h' => simp only [map_add, TensorProduct.tmul_add, h, h', LinearMap.zero_apply]
  | tmul d' y =>
    have hb := barDiff_barDiff m (cons (m + 1) (d ⊗ₜ cons m (d' ⊗ₜ y)))
    rw [barDiff_succ_cons, mulFirst_tmul_cons, map_sub, sub_eq_zero] at hb
    rw [LinearMap.comp_apply, modDiff_tmul_cons, map_sub, modDiff_tmul_cons, ha, h x (d * d') y,
      h x d, barDiff_succ_cons, mulFirst_tmul_cons, TensorProduct.tmul_sub, map_sub, hb,
      LinearMap.zero_apply]
    abel

/-- The element `z` of `N ⊗ D^{⊗m}` is a cycle of the complex of `N`. For `m = 0` every element is a
cycle. -/
abbrev IsModCycle (a : N ⊗[k] D →ₗ[k] N) (m : ℕ) (z : N ⊗[k] ⨂[k]^m D) : Prop :=
  IsCycle (X := fun m ↦ N ⊗[k] ⨂[k]^m D) (modDiff a) m z

/-- A right module `N` over `D` is H-unitary if the complex `⋯ → N ⊗ D^{⊗2} → N ⊗ D → N → 0` is
exact. That `a` is an action, `IsRightAction a`, is a separate hypothesis where it is needed. -/
abbrev IsHUnitary (a : N ⊗[k] D →ₗ[k] N) : Prop :=
  IsExact (X := fun m ↦ N ⊗[k] ⨂[k]^m D) (modDiff a)

/-- The differential is natural with respect to linear maps which are compatible with the
actions. -/
theorem rTensor_modDiff {N' : Type*} [AddCommGroup N'] [Module k N'] {a : N ⊗[k] D →ₗ[k] N}
    {a' : N' ⊗[k] D →ₗ[k] N'} {f : N →ₗ[k] N'} (hf : ∀ x d, f (a (x ⊗ₜ d)) = a' (f x ⊗ₜ d)) (m : ℕ)
    (z : N ⊗[k] ⨂[k]^(m + 1) D) :
    f.rTensor _ (modDiff a m z) = modDiff a' m (f.rTensor _ z) := by
  suffices h : f.rTensor _ ∘ₗ modDiff a m = modDiff a' m ∘ₗ f.rTensor _ from
    congrArg (fun f ↦ f z) h
  refine hom_ext_tmul_cons fun x d y ↦ ?_
  simp only [LinearMap.comp_apply, modDiff_tmul_cons, map_sub, LinearMap.rTensor_tmul, hf]

/-- The right action of `D` on `M ⊗ N` through the second factor. -/
noncomputable def tensorAction (M : Type*) [AddCommGroup M] [Module k M] (a : N ⊗[k] D →ₗ[k] N) :
    (M ⊗[k] N) ⊗[k] D →ₗ[k] M ⊗[k] N :=
  a.lTensor M ∘ₗ (TensorProduct.assoc k M N D).toLinearMap

omit [IsScalarTower k D D] [SMulCommClass k D D] in
@[simp]
theorem tensorAction_tmul (M : Type*) [AddCommGroup M] [Module k M] (a : N ⊗[k] D →ₗ[k] N) (x : M)
    (y : N) (d : D) : tensorAction M a ((x ⊗ₜ y) ⊗ₜ d) = x ⊗ₜ a (y ⊗ₜ d) := rfl

omit [IsScalarTower k D D] [SMulCommClass k D D] in
theorem IsRightAction.tensor (M : Type*) [AddCommGroup M] [Module k M] {a : N ⊗[k] D →ₗ[k] N}
    (ha : IsRightAction a) : IsRightAction (tensorAction M a) := fun t d d' ↦ by
  induction t with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x y => simp only [tensorAction_tmul, ha y d d']

/-- If `N` is H-unitary and `M` is flat, then `M ⊗ N` is H-unitary. -/
theorem IsHUnitary.tensor (M : Type*) [AddCommGroup M] [Module k M] [Module.Flat k M]
    {a : N ⊗[k] D →ₗ[k] N} (ha : IsRightAction a) (h : IsHUnitary a) :
    IsHUnitary (tensorAction M a) := by
  refine .of_equiv (fun m ↦ TensorProduct.assoc k M N _) (fun m z ↦ ?_)
    (h.lTensor M (modDiff_modDiff ha))
  suffices hc : (TensorProduct.assoc k M N _).toLinearMap ∘ₗ modDiff (tensorAction M a) m =
      (modDiff a m).lTensor M ∘ₗ (TensorProduct.assoc k M N _).toLinearMap from
    congrArg (fun f ↦ f z) hc
  refine hom_ext_tmul_cons fun t d y ↦ ?_
  induction t with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x n =>
    simp only [LinearMap.comp_apply, modDiff_tmul_cons, map_sub, LinearEquiv.coe_toLinearMap,
      tensorAction_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.tmul_sub]

/-- An H-unitary module `N` is generated by the elements `x d`. -/
theorem IsHUnitary.surjective {a : N ⊗[k] D →ₗ[k] N} (h : IsHUnitary a) :
    Function.Surjective a := fun x ↦ by
  -- the isomorphism `N ⊗ D^{⊗0} ≃ N`
  let e : N ⊗[k] ⨂[k]^0 D →ₗ[k] N := (TensorProduct.rid k N).toLinearMap ∘ₗ
    (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap.lTensor N
  have he (z : N ⊗[k] ⨂[k]^1 D) : e (modDiff a 0 z) ∈ LinearMap.range a := by
    obtain ⟨z, rfl⟩ := ((cons 0).lTensor N).surjective z
    induction z with
    | add z z' h h' => simp only [map_add]; exact add_mem h h'
    | tmul y t =>
      induction t with
      | add t t' h h' => simp only [TensorProduct.tmul_add, map_add]; exact add_mem h h'
      | tmul d c =>
        rw [LinearEquiv.lTensor_tmul, modDiff_tmul_cons, barDiff_zero, LinearMap.zero_apply,
          TensorProduct.tmul_zero, sub_zero]
        exact ⟨PiTensorProduct.isEmptyEquiv (Fin 0) c • y ⊗ₜ d, by simp [e]⟩
  obtain ⟨w, hw⟩ := h 0 (x ⊗ₜ tprod k Fin.elim0) trivial
  have := he w
  rw [hw] at this
  simpa [e] using this

omit [Module k D] [IsScalarTower k D D] [SMulCommClass k D D] in
theorem isRightAction_mul' [Module k D] [IsScalarTower k D D] [SMulCommClass k D D] :
    IsRightAction (LinearMap.mul' k D) := fun x d d' ↦ mul_assoc x d d'

/-- For the right module `N = D` the differentials are those of the bar complex of `D`, if
`D ⊗ D^{⊗m}` is identified with `D^{⊗(m+1)}`. -/
theorem cons_modDiff_mul' (m : ℕ) (z : D ⊗[k] ⨂[k]^(m + 1) D) :
    cons m (modDiff (LinearMap.mul' k D) m z) = barDiff (m + 1) (cons (m + 1) z) := by
  suffices h : (cons m).toLinearMap ∘ₗ modDiff (LinearMap.mul' k D) m =
      barDiff (m + 1) ∘ₗ (cons (m + 1)).toLinearMap from congrArg (fun f ↦ f z) h
  refine hom_ext_tmul_cons fun x d y ↦ ?_
  simp only [LinearMap.comp_apply, modDiff_tmul_cons, map_sub, LinearEquiv.coe_toLinearMap,
    LinearMap.mul'_apply, barDiff_succ_cons, mulFirst_tmul_cons]

end Module

/-- An algebra `D` is H-unital if and only if the right module `D` is H-unitary. -/
theorem isHUnital_iff_isHUnitary {k : Type*} [CommRing k] {D : Type*} [NonUnitalRing D]
    [Module k D] [IsScalarTower k D D] [SMulCommClass k D D] :
    IsHUnital k D ↔ IsHUnitary (LinearMap.mul' k D) := by
  have key (m : ℕ) (z : D ⊗[k] ⨂[k]^m D) :
      IsModCycle (LinearMap.mul' k D) m z ↔ barDiff m (cons m z) = 0 := by
    cases m with
    | zero => exact iff_of_true trivial rfl
    | succ m => rw [← cons_modDiff_mul', LinearEquiv.map_eq_zero_iff]; rfl
  rw [isHUnital_iff]
  refine forall_congr' fun m ↦ ((cons m).toEquiv.forall_congr fun z ↦ imp_congr (key m z) ?_).symm
  refine (cons (m + 1)).toEquiv.exists_congr fun w ↦ ?_
  change _ ↔ barDiff (m + 1) (cons (m + 1) w) = cons m z
  rw [← cons_modDiff_mul', EmbeddingLike.apply_eq_iff_eq]

end HUnital
