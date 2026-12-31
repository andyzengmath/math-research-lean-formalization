module

public import HUnital.IdealComplex
public import Mathlib.Algebra.Homology.Refinements

/-!
# Excision for the bar complex

This file proves Lemma A.4 of the paper *Finite factorization and excision for singular foliation
algebras*, label `lem:bar-excision`. The same statement is Lemma 2.3 of the papers *Negative
algebraic K-theory of smooth kernel algebras* and *Coarse stabilization and negative classes for
singular foliations*. Let `0 → J → E → Q → 0` be an extension of algebras over a field. If `J` is
H-unital, then the map from the bar complex of `E` to the bar complex of `Q` is a quasi-isomorphism
(`quasiIso_barComplexMap`). Consequently `E` is H-unital if `J` and `Q` are
(`IsHUnital.of_extension`), and `Q` is H-unital if `J` and `E` are (`IsHUnital.of_quotient`).

The paper filters the kernel of `Bar(E) → Bar(Q)` by the number of factors from a complement of `J`.
The proof here does not choose a complement. It applies the second step of `HUnital.IdealComplex` to
the right module `N = k` over `Q` with the zero action. In positive degrees the complex of `N` is
the bar complex with the differential `-b`. In degree zero it is `k`, and the map from the complex
over `E` to the one over `Q` is the identity there. So the kernel of `Bar(E) → Bar(Q)` is acyclic
(`exists_barDiff_eq_of_barMap_eq_zero`).
-/

@[expose] public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace HUnital

universe u v

section Extension

variable {k : Type u} [Field k] {J E Q : Type v} [NonUnitalRing J] [Module k J]
  [IsScalarTower k J J] [SMulCommClass k J J] [NonUnitalRing E] [Module k E] [IsScalarTower k E E]
  [SMulCommClass k E E] [NonUnitalRing Q] [Module k Q] [IsScalarTower k Q Q] [SMulCommClass k Q Q]
  {i : J →ₙₐ[k] E} {q : E →ₙₐ[k] Q}

omit [IsScalarTower k J J] [SMulCommClass k J J] [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
/-- The right action of `E` on the kernel `J` of a homomorphism `q : E → Q`. -/
theorem exists_rightAction_ideal (hi : Function.Injective i) (hiq : Function.Exact i q) :
    ∃ r : J ⊗[k] E →ₗ[k] J, ∀ j e, i (r (j ⊗ₜ e)) = i j * e := by
  let e := LinearEquiv.ofInjective i.toLinearMap hi
  let f : J ⊗[k] E →ₗ[k] LinearMap.range i.toLinearMap :=
    (LinearMap.mul' k E ∘ₗ i.toLinearMap.rTensor E).codRestrict _ fun t ↦ by
      induction t with
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
      | tmul j e =>
        refine (hiq (i j * e)).1 ?_
        rw [map_mul, hiq.apply_apply_eq_zero, zero_mul]
  refine ⟨e.symm.toLinearMap ∘ₗ f, fun j x ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f (j ⊗ₜ x)))

omit [IsScalarTower k E E] [SMulCommClass k E E] [IsScalarTower k Q Q] [SMulCommClass k Q Q] in
theorem barMap_surjective (hq : Function.Surjective q) (m : ℕ) :
    Function.Surjective (barMap q m) := by
  induction m with
  | zero =>
    intro y
    refine ⟨(PiTensorProduct.isEmptyEquiv (Fin 0) y) • tprod k Fin.elim0,
      (PiTensorProduct.isEmptyEquiv (Fin 0)).injective ?_⟩
    rw [map_smul, map_smul, barMap_tprod, isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]
  | succ m ih =>
    intro y
    obtain ⟨y, rfl⟩ := (cons m).surjective y
    obtain ⟨z, rfl⟩ := TensorProduct.map_surjective (g := q.toLinearMap) hq ih y
    refine ⟨cons m z, ?_⟩
    induction z with
    | add z z' h h' => simp only [map_add, h, h']
    | tmul e y => rw [barMap_cons]; rfl

/-- The kernel of `Bar(E) → Bar(Q)` is acyclic if the ideal `J` is H-unital. -/
theorem exists_barDiff_eq_of_barMap_eq_zero (hi : Function.Injective i) (hiq : Function.Exact i q)
    (hq : Function.Surjective q) (hJ : IsHUnital k J) (m : ℕ) (z : ⨂[k]^(m + 1) E)
    (hz : barDiff m z = 0) (hqz : barMap q (m + 1) z = 0) :
    ∃ w, barDiff (m + 1) w = z ∧ barMap q (m + 2) w = 0 := by
  obtain ⟨r, hr⟩ := exists_rightAction_ideal hi hiq
  -- the module `k` with the zero action
  let N := ⨂[k]^0 Q
  let x : N := tprod k Fin.elim0
  let l (M : Type _) [AddCommGroup M] [Module k M] : N ⊗[k] M →ₗ[k] M :=
    (TensorProduct.lid k M).toLinearMap ∘ₗ
      (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap.rTensor M
  have hl (M : Type _) [AddCommGroup M] [Module k M] (y : M) : l M (x ⊗ₜ y) = y := by
    simp [l, x]
  have hdiff (m : ℕ) (t : N ⊗[k] ⨂[k]^(m + 1) E) :
      l _ (modDiff (restrictAction q (0 : N ⊗[k] Q →ₗ[k] N)) m t) = -barDiff m (l _ t) := by
    suffices h : l _ ∘ₗ modDiff (restrictAction q (0 : N ⊗[k] Q →ₗ[k] N)) m = -barDiff m ∘ₗ l _ from
      congrArg (fun f ↦ f t) h
    refine hom_ext_tmul_cons fun c e y ↦ ?_
    rw [LinearMap.comp_apply, modDiff_tmul_cons, restrictAction_tmul, LinearMap.zero_apply,
      TensorProduct.zero_tmul, zero_sub]
    simp [l]
  have hmap (m : ℕ) (t : N ⊗[k] ⨂[k]^m E) :
      l _ ((barMap q m).lTensor N t) = barMap q m (l _ t) := by
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul c y => simp [l]
  obtain ⟨w, hw, hqw⟩ := exists_modDiff_eq_of_map_eq_zero hi hiq hq hr hJ
    (a := (0 : N ⊗[k] Q →ₗ[k] N)) (fun _ _ _ ↦ rfl) (m + 1) (x ⊗ₜ z)
    ((by
      obtain ⟨z, rfl⟩ := (cons m).surjective z
      have h : modDiff (restrictAction q (0 : N ⊗[k] Q →ₗ[k] N)) m = -(barDiff m).lTensor N := by
        refine hom_ext_tmul_cons fun c e y ↦ ?_
        rw [modDiff_tmul_cons, restrictAction_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul,
          zero_sub]
        rfl
      rw [h, LinearMap.neg_apply, LinearMap.lTensor_tmul, hz, TensorProduct.tmul_zero, neg_zero]) :
        modDiff (restrictAction q (0 : N ⊗[k] Q →ₗ[k] N)) m (x ⊗ₜ z) = 0)
    (by rw [LinearMap.lTensor_tmul, hqz, TensorProduct.tmul_zero])
  refine ⟨-l _ w, ?_, ?_⟩
  · rw [map_neg, ← hdiff, hw, hl]
  · rw [map_neg, ← hmap, hqw, map_zero, neg_zero]

end Extension

section QuasiIso

/-- A map of complexes of modules is a quasi-isomorphism in degree `j` if it satisfies the following
conditions: a cycle is a boundary if its image is a boundary, and every cycle in the target is the
sum of the image of a cycle and a boundary. -/
theorem quasiIsoAt_of_forall {ι : Type*} {c : ComplexShape ι} {R : Type u} [Ring R]
    {K L : HomologicalComplex (ModuleCat.{max u v} R) c} (φ : K ⟶ L) {i j l : ι}
    (hi : c.prev j = i) (hl : c.next j = l)
    (h₁ : ∀ x : K.X j, K.d j l x = 0 → ∀ y : L.X i, L.d i j y = φ.f j x → ∃ x', K.d i j x' = x)
    (h₂ : ∀ y : L.X j, L.d j l y = 0 → ∃ x y', K.d j l x = 0 ∧ φ.f j x + L.d i j y' = y) :
    QuasiIsoAt φ j := by
  -- a surjection from a free module
  have hepi (A : ModuleCat.{max u v} R) :
      Epi (ModuleCat.ofHom (Finsupp.linearCombination R (id : A → A))) :=
    (ModuleCat.epi_iff_surjective _).2 (Finsupp.linearCombination_id_surjective R A)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap φ j) := by
    rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements φ i j l hi hl]
    intro A x hx y hxy
    choose f hf using fun a : A ↦ h₁ (x a) (congrArg (fun g ↦ g.hom a) hx) (y a)
      (congrArg (fun g ↦ g.hom a) hxy).symm
    refine ⟨.of R (A →₀ R), _, hepi A, ModuleCat.ofHom (Finsupp.linearCombination R f), ?_⟩
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_)
    simpa using (hf a).symm
  have hepi' : Epi (HomologicalComplex.homologyMap φ j) := by
    rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements φ i j l hi hl]
    intro A y hy
    choose f g hf hg using fun a : A ↦ h₂ (y a) (congrArg (fun g ↦ g.hom a) hy)
    refine ⟨.of R (A →₀ R), _, hepi A, ModuleCat.ofHom (Finsupp.linearCombination R f), ?_,
      ModuleCat.ofHom (Finsupp.linearCombination R g), ?_⟩
    · refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_)
      simpa using hf a
    · refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_)
      simpa using (hg a).symm
  exact isIso_of_mono_of_epi _

end QuasiIso

section Main

variable {k : Type u} [Field k] {J E Q : Type v} [NonUnitalRing J] [Module k J]
  [IsScalarTower k J J] [SMulCommClass k J J] [NonUnitalRing E] [Module k E] [IsScalarTower k E E]
  [SMulCommClass k E E] [NonUnitalRing Q] [Module k Q] [IsScalarTower k Q Q] [SMulCommClass k Q Q]
  {i : J →ₙₐ[k] E} {q : E →ₙₐ[k] Q}

/-- **Lemma A.4**, bar excision: for an extension `0 → J → E → Q → 0` of algebras over a field with
an H-unital ideal `J` the map `Bar(E) → Bar(Q)` is a quasi-isomorphism. -/
theorem quasiIso_barComplexMap (hi : Function.Injective i) (hiq : Function.Exact i q)
    (hq : Function.Surjective q) (hJ : IsHUnital k J) : QuasiIso (barComplexMap q) := by
  rw [quasiIso_iff]
  intro m
  cases m with
  | zero => exact (quasiIsoAt_iff_exactAt _ _ exactAt_barComplex_zero).2 exactAt_barComplex_zero
  | succ m =>
    have key := exists_barDiff_eq_of_barMap_eq_zero hi hiq hq hJ
    refine quasiIsoAt_of_forall _ (i := m + 2) (l := m) (by simp) (by simp) ?_ ?_
    · intro (x : ⨂[k]^(m + 1) E) hx (y : ⨂[k]^(m + 2) Q) hy
      have hx' : barDiff m x = 0 := (barComplex_d_apply_eq_zero_iff m x).1 hx
      have hy' : barDiff (m + 1) y = barMap q (m + 1) x := (barComplex_d_apply m y).symm.trans hy
      obtain ⟨y, rfl⟩ := barMap_surjective hq (m + 2) y
      obtain ⟨w, hw, -⟩ := key m (x - barDiff (m + 1) y)
        (by rw [map_sub, hx', barDiff_barDiff, sub_zero])
        (by rw [map_sub, barMap_barDiff, hy', sub_self])
      exact ⟨w + y, (barComplex_d_apply m _).trans (by rw [map_add, hw, sub_add_cancel])⟩
    · intro (y : ⨂[k]^(m + 1) Q) hy
      have hy' : barDiff m y = 0 := (barComplex_d_apply_eq_zero_iff m y).1 hy
      obtain ⟨z, rfl⟩ := barMap_surjective hq (m + 1) y
      refine Exists.imp (fun x hx ↦ ⟨0, (barComplex_d_apply_eq_zero_iff m x).2 hx.1,
          (congrArg _ (map_zero _)).trans ((add_zero _).trans hx.2)⟩)
        (?_ : ∃ x, barDiff m x = 0 ∧ barMap q (m + 1) x = barMap q (m + 1) z)
      cases m with
      | zero => exact ⟨z, rfl, rfl⟩
      | succ m =>
        obtain ⟨w, hw, hqw⟩ := key m (barDiff (m + 1) z) (barDiff_barDiff m z)
          (by rw [barMap_barDiff, hy'])
        exact ⟨z - w, by rw [map_sub, hw, sub_self], by rw [map_sub, hqw, sub_zero]⟩

/-- An extension of an H-unital algebra by an H-unital ideal is H-unital. -/
theorem IsHUnital.of_extension (hi : Function.Injective i) (hiq : Function.Exact i q)
    (hq : Function.Surjective q) (hJ : IsHUnital k J) (hQ : IsHUnital k Q) : IsHUnital k E := by
  have := quasiIso_barComplexMap hi hiq hq hJ
  exact fun m ↦ (exactAt_iff_of_quasiIsoAt (barComplexMap q) m).2 (hQ m)

/-- The quotient of an H-unital algebra by an H-unital ideal is H-unital. -/
theorem IsHUnital.of_quotient (hi : Function.Injective i) (hiq : Function.Exact i q)
    (hq : Function.Surjective q) (hJ : IsHUnital k J) (hE : IsHUnital k E) : IsHUnital k Q := by
  have := quasiIso_barComplexMap hi hiq hq hJ
  exact fun m ↦ (exactAt_iff_of_quasiIsoAt (barComplexMap q) m).1 (hE m)

end Main

end HUnital
