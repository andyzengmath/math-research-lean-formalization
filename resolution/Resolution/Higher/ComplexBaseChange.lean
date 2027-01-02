module

public import Resolution.Higher.BaseChange
public import Resolution.Higher.MappingBaseChange
public import Resolution.Higher.Slots

/-!
# Extension of scalars for morphisms between structures on complexes

Let `φ : R → R'` be a homomorphism of algebras, and let commuting frames of derivations of `R` and
of `R'` be compatible with `φ`, where the frame for `R` is linearly independent. Every structure of
an `L∞`-algebroid on a finite complex of free modules over `R`, with the anchor given by the frame,
has a unique extension to `R'` (`FreeComplex.IsAlgebroid.existsUnique_baseChange`). This file treats
the morphisms between such structures.

* `FreeComplex.existsUnique_homExtends`: every `L∞`-morphism extends in exactly one way. Here the
  two complexes may have different lengths and ranks; their terms with index zero have the same
  frame, up to the numbering.
* `FreeComplex.weightZeroHomotopic_of_homExtends`: the extensions of two morphisms that are
  homotopic with weight zero are homotopic with weight zero.
* `FreeComplex.nonempty_weightZeroMaps_iso`: if `φ` is injective, then the space of morphisms of
  weight zero over `R'` is isomorphic to the space of those over `R`.
* `FreeComplex.existsUnique_extends_of_mem_range`, `FreeComplex.exists_homExtends_of_mem_range`: if
  `φ` is injective, then a structure over `R'` comes from a unique structure over `R` if its
  brackets send the words in the elements over `R` to elements over `R`, and the same holds for
  morphisms.

Let `R` be a polynomial ring, and let the frames of the complexes have weights. The elements of
given weight over `R'` are the images of those over `R`. A multilinear operation over `R'` has the
weight `v` if and only if its coefficients on frame elements are the images of homogeneous
polynomials of the degrees that are given by `v` and the weights (`FreeComplex.hasWeight_map_iff`).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum HolFol HolFol.GSym
open scoped Matrix

namespace Resolution

/-! ### The modules that are spanned by frames of derivations -/

section Span

variable {k R R' I : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [Fintype I] {φ : R →ₐ[k] R'} {D : I → Derivation k R R} {D' : I → Derivation k R' R'}

/-- The module that is spanned by commuting derivations is closed under the commutator. -/
private theorem lie_mem_span (comm : ∀ a b, ⁅D a, D b⁆ = 0) :
    ∀ X ∈ Submodule.span R (Set.range D), ∀ Y ∈ Submodule.span R (Set.range D),
      ⁅X, Y⁆ ∈ Submodule.span R (Set.range D) := fun X hX Y hY ↦ by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hX
  obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hY
  rw [lie_sum_smul comm]
  exact (Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, rfl⟩

variable (φ D') in
/-- The map that sends the combination `∑ uₐ Dₐ` of an independent frame to `∑ φ (uₐ) D'ₐ`. -/
private def spanMap (indep : LinearIndependent R D) :
    Submodule.span R (Set.range D) →ₗ[k] (⊤ : Submodule R' (Derivation k R' R')) where
  toFun X := ⟨∑ a, φ ((Module.Basis.span indep).equivFun X a) • D' a, Submodule.mem_top⟩
  map_add' X Y := Subtype.ext <| by
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rfl
  map_smul' r X := Subtype.ext <| by
    have h (a) : (Module.Basis.span indep).equivFun (r • X) a =
        r • (Module.Basis.span indep).equivFun X a :=
      congrFun (((Module.Basis.span indep).equivFun.toLinearMap.restrictScalars k).map_smul r X) a
    simp only [h, map_smul, smul_assoc, ← Finset.smul_sum]
    rfl

private theorem spanMap_eq (indep : LinearIndependent R D) {X : Submodule.span R (Set.range D)}
    {u : I → R} (h : X.1 = ∑ a, u a • D a) :
    (spanMap φ D' indep X).1 = ∑ a, φ (u a) • D' a := by
  have e : (Module.Basis.span indep).equivFun X = u := by
    rw [← LinearEquiv.eq_symm_apply, Module.Basis.equivFun_symm_apply]
    refine Subtype.ext (h.trans ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.span_apply]
  exact congrArg (fun u : I → R ↦ ∑ a, φ (u a) • D' a) e

private theorem spanMap_injective (hφ : Function.Injective φ)
    (compat : ∀ a f, D' a (φ f) = φ (D a f)) (indep : LinearIndependent R D) :
    Function.Injective (spanMap φ D' indep) := by
  refine (injective_iff_map_eq_zero _).2 fun X hX ↦ Subtype.ext (Derivation.ext fun f ↦ hφ ?_)
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 X.2
  have h : (spanMap φ D' indep X).1 (φ f) = 0 := by rw [hX]; rfl
  rw [spanMap_eq indep hu.symm, _root_.sum_apply] at h
  rw [← hu, _root_.sum_apply, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) (h.trans (map_zero φ).symm)
  rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, compat]

/-- The map `spanMap` is a strict morphism over `φ` between the Lie–Rinehart algebras. -/
private theorem isStrictHomOver_spanMap (compat : ∀ a f, D' a (φ f) = φ (D a f))
    (indep : LinearIndependent R D) (comm : ∀ a b, ⁅D a, D b⁆ = 0)
    (comm' : ∀ a b, ⁅D' a, D' b⁆ = 0) :
    IsStrictHomOver (ofCommHom φ)
      (LInfAlgebroid.ofDerivations (Submodule.span R (Set.range D))
        (lie_mem_span comm)).toPreLInfAlgebroid
      (LInfAlgebroid.ofDerivations (⊤ : Submodule R' (Derivation k R' R'))
        fun _ _ _ _ ↦ Submodule.mem_top).toPreLInfAlgebroid (spanMap φ D' indep) := by
  let ℓ := LInfAlgebroid.ofDerivations (k := k) (Submodule.span R (Set.range D)) (lie_mem_span comm)
  let ℓ' := LInfAlgebroid.ofDerivations (⊤ : Submodule R' (Derivation k R' R'))
    fun _ _ _ _ ↦ Submodule.mem_top
  have hsum (X : Submodule.span R (Set.range D)) : ∃ u : I → R, X.1 = ∑ a, u a • D a := by
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 X.2
    exact ⟨u, hu.symm⟩
  have hmem (i) (X : Submodule.span R (Set.range D)) (hX : X ∈ (DGModule.ofDerivations _).gr i) :
      spanMap φ D' indep X ∈ (DGModule.ofDerivations (⊤ : Submodule R' _)).gr i := by
    rcases DGModule.mem_ofDerivations_gr.1 hX with h | rfl
    · exact DGModule.mem_ofDerivations_gr.2 (.inl h)
    · rw [map_zero]; exact zero_mem _
  refine ⟨⟨hmem, fun f X ↦ Subtype.ext ?_⟩, fun c ↦ ?_, fun f c ↦ ?_⟩
  · obtain ⟨u, hX⟩ := hsum X
    have e : (f • X).1 = ∑ a, (f • u) a • D a := by
      rw [Submodule.coe_smul, hX, Finset.smul_sum]
      simp only [Pi.smul_apply, smul_assoc]
    rw [spanMap_eq indep e]
    change _ = φ f • (spanMap φ D' indep X).1
    rw [spanMap_eq indep hX, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]
  · induction c using GSym.induction with
    | one => rw [ℓ.q_one, map_zero, map_one, ℓ'.q_one]
    | add c c' h h' => simp only [map_add, h, h']
    | smul r c h => simp only [map_smul, h]
    | mul i X _ c _ =>
      refine Subtype.ext ?_
      obtain ⟨u, hX⟩ := hsum X
      obtain ⟨v, hY⟩ := hsum (letter _ c)
      have e := LInfAlgebroid.ofDerivations_q_ι_mul _ (lie_mem_span comm) X c
      rw [hX, hY, lie_sum_smul comm] at e
      rw [GSym.map_ι_mul, LInfAlgebroid.ofDerivations_q_ι_mul, letter_map, spanMap_eq indep hX,
        spanMap_eq indep hY, spanMap_eq indep e, lie_sum_smul comm']
      simp only [frameBracket, compat, map_sum, map_sub, map_mul]
  · obtain ⟨u, hX⟩ := hsum (letter _ c)
    have h₁ : ℓ.Q f c = ∑ a, u a * D a f := by
      rw [(LInfAlgebroid.strictAnchor_ofDerivations _ _).Q_apply,
        LInfAlgebroid.ofDerivations_Q_ι, hX, _root_.sum_apply]
      exact (congrArg (· + _) (smul_zero _)).trans (zero_add _)
    have h₂ : ℓ'.Q (φ f) (GSym.map _ hmem c) = ∑ a, φ (u a) * D' a (φ f) := by
      rw [(LInfAlgebroid.strictAnchor_ofDerivations _ _).Q_apply, letter_map,
        LInfAlgebroid.ofDerivations_Q_ι, spanMap_eq indep hX, _root_.sum_apply]
      exact (congrArg (· + _) (smul_zero _)).trans (zero_add _)
    refine (congrArg φ h₁).trans (Eq.trans ?_ h₂.symm)
    simp only [compat, map_sum, map_mul]

end Span

namespace FreeComplex

/-! ### Structures and morphisms on complexes -/

section Extension

variable {k R R' : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {φ : R →ₐ[k] R'} {n : ℕ} {F G : FreeComplex R}
  {D : Fin n → Derivation k R R} {D' : Fin n → Derivation k R' R'}
  {e₀ : Fin n ≃ Fin (F.rank 0)} {e₁ : Fin n ≃ Fin (G.rank 0)}

/-- The coefficients of the anchor of an element are the entries of the image of its first component
under the first matrix. -/
private theorem anchor_eq_sum (x : F.Total) :
    F.anchor (D ∘ e₀.symm) x = ∑ a, (F.d 0 *ᵥ x 0) (e₀ a) • D a := by
  rw [anchor_apply]
  refine (Fintype.sum_equiv e₀ _ _ fun a ↦ ?_).symm
  rw [Function.comp_apply, e₀.symm_apply_apply]

private theorem anchor_mem_span (x : F.Total) :
    F.anchor (D ∘ e₀.symm) x ∈ Submodule.span R (Set.range D) :=
  (Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, (anchor_eq_sum x).symm⟩

/-- The anchor of the image of an element over `R'`. -/
private theorem anchor_totalMap (x : F.Total) :
    (F.baseChange φ).anchor (D' ∘ e₀.symm) (F.totalMap φ x) =
      ∑ a, φ ((F.d 0 *ᵥ x 0) (e₀ a)) • D' a := by
  refine (anchor_eq_sum (F := F.baseChange φ) (D := D') (e₀ := e₀) _).trans ?_
  exact Finset.sum_congr rfl fun a _ ↦
    congrArg (· • D' a) (RingHom.map_mulVec (φ : R →+* R') (F.d 0) (x 0) (e₀ a)).symm

/-- The anchors over `R` and over `R'` correspond to each other under the map of the spans. -/
private theorem anchor_totalMap_eq_spanMap (indep : LinearIndependent R D) (x : F.Total) :
    ((F.baseChange φ).anchor (D' ∘ e₀.symm)).codRestrict ⊤ (fun _ ↦ Submodule.mem_top)
        (F.totalMap φ x) =
      spanMap φ D' indep ((F.anchor (D ∘ e₀.symm)).codRestrict _ anchor_mem_span x) :=
  Subtype.ext <| (anchor_totalMap x).trans <| (spanMap_eq indep (anchor_eq_sum x)).symm

/-- The value of an extended anchor on a function that comes from `R`. -/
private theorem anchor_totalMap_apply (compat : ∀ a f, D' a (φ f) = φ (D a f)) (x : F.Total)
    (f : R) : (F.baseChange φ).anchor (D' ∘ e₀.symm) (F.totalMap φ x) (φ f) =
      φ (F.anchor (D ∘ e₀.symm) x f) := by
  rw [anchor_totalMap, anchor_eq_sum]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, compat, map_sum, map_mul]

variable {s : LInfAlgebroid (F.gradedModule k)} {t : LInfAlgebroid (G.gradedModule k)}
  {s' : LInfAlgebroid ((F.baseChange φ).gradedModule k)}
  {t' : LInfAlgebroid ((G.baseChange φ).gradedModule k)}

/-- The product of two consecutive matrices is zero also over `R'`. -/
theorem baseChange_d_mul_d (h : ∀ i, F.d i * F.d (i + 1) = 0) (i : ℕ) :
    (F.baseChange φ).d i * (F.baseChange φ).d (i + 1) = 0 := by
  have e := Matrix.map_mul (f := (φ : R →+* R')) (L := F.d i) (M := F.d (i + 1))
  rw [h i] at e
  exact e.symm.trans (Matrix.map_zero _ (map_zero φ))

/-- The map that applies an injective `φ` to the coefficients is injective. -/
theorem totalMap_injective (hφ : Function.Injective φ) (F : FreeComplex R) :
    Function.Injective (F.totalMap φ) := fun _ _ h ↦
  funext fun i ↦ funext fun b ↦ hφ (congrFun (congrFun h i) b)

/-- **Restriction of structures.** Let `φ` be injective, and let the frames `D` and `D'` be
compatible with `φ`. Let `s'` be a structure on the complex over `R'`, with the given differential
and with the anchor for `D'`, whose brackets send the words in the elements over `R` to elements
over `R`. Then `s'` is the extension of exactly one structure on the complex over `R` with the given
differential and with the anchor for `D`. -/
theorem existsUnique_extends_of_mem_range (hφ : Function.Injective φ)
    (compat : ∀ a f, D' a (φ f) = φ (D a f))
    (hs' : (F.baseChange φ).IsAlgebroid (D' ∘ e₀.symm) s')
    (range : ∀ c, s'.q (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) ∈
      LinearMap.range (F.totalMap φ)) :
    ∃! s : LInfAlgebroid (F.gradedModule k), F.IsAlgebroid (D ∘ e₀.symm) s ∧ F.Extends φ s s' := by
  have hj := isBaseChange_totalMap F φ
  have inj := totalMap_injective hφ F
  let q : GSym (F.gradedModule k).gr →ₗ[k] F.Total :=
    (LinearEquiv.ofInjective _ inj).symm.toLinearMap ∘ₗ
      (s'.q ∘ₗ (GSym.map (F.totalMap φ) hj.map_mem).toLinearMap).codRestrict _ range
  have hq (c) : F.totalMap φ (q c) = s'.q (GSym.map (F.totalMap φ) hj.map_mem c) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective _ inj).apply_symm_apply ⟨_, range c⟩)
  let Q : R →ₗ[k] GSym (F.gradedModule k).gr →ₗ[k] R := LinearMap.mk₂ k
    (fun f c ↦ F.anchor (D ∘ e₀.symm) (letter _ c) f)
    (fun f g c ↦ map_add _ f g)
    (fun r f c ↦ (F.anchor (D ∘ e₀.symm) (letter _ c)).toLinearMap.map_smul r f)
    (fun f c c' ↦ by rw [map_add, map_add]; rfl)
    fun r f c ↦ by
      rw [map_smul]
      exact congrArg (fun X : Derivation k R R ↦ X f)
        ((F.anchor (D ∘ e₀.symm)).restrictScalars k |>.map_smul r (letter _ c))
  have hQ (f c) : φ (Q f c) = s'.Q (φ f) (GSym.map (F.totalMap φ) hj.map_mem c) := by
    rw [((F.baseChange φ).strictAnchor _).Q_apply, letter_map, hs'.Q_ι,
      anchor_totalMap_apply compat]
    exact ((congrArg (· + _) (smul_zero _)).trans (zero_add _)).symm
  obtain ⟨s, hsq, hsQ⟩ := LInfAlgebroid.exists_restrict (ofCommHom φ) hφ inj hj.map_mem hj.map_smul
    s' hq hQ
  refine ⟨s, ⟨⟨fun x ↦ inj ?_, LinearMap.ext fun x ↦ Derivation.ext fun f ↦ hφ ?_⟩, ?_⟩, ?_⟩
  · rw [hsq, hq, GSym.map_ι, hs'.differential, totalMap_differential]
  · rw [s.anchor_apply, hsQ, hQ, GSym.map_ι, hs'.Q_ι, anchor_totalMap_apply compat]
  · exact ⟨hj.toIsSemilinear, fun c ↦ by rw [hsq]; exact hq c,
      fun f c ↦ by rw [hsQ]; exact hQ f c⟩
  · rintro t ⟨-, ht⟩
    refine LInfAlgebroid.eq_of_q_of_Q (LinearMap.ext fun c ↦ inj ?_)
      (LinearMap.ext fun f ↦ LinearMap.ext fun c ↦ hφ ?_)
    · rw [hsq, hq]; exact ht.map_q c
    · rw [hsQ, hQ]; exact ht.map_Q f c

variable [Algebra ℚ k]

/-- The `L∞`-morphism `Φ'` over `R'` extends the `L∞`-morphism `Φ` over `R`: the map that applies
`φ` to the coefficients commutes with the Taylor coefficients. Since the Taylor coefficients are
multilinear and the frame elements over `R'` are the images of those over `R`, this means that the
values of `Φ'` on frame elements are the images of those of `Φ`. -/
def HomExtends (Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid)
    (Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid) : Prop :=
  ∀ c, Φ'.F (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) =
    G.totalMap φ (Φ.F c)

/-- **Extension of scalars for `L∞`-morphisms between complexes.** Let the commuting frames `D` and
`D'` of derivations of `R` and of `R'` be compatible with `φ`, and let `D` be independent. Let `s`
and `t` be structures on complexes over `R` whose anchors are given by `D`, and let `s'` and `t'` be
their extensions to `R'`, with the anchors for `D'`. Then every `L∞`-morphism from `s` to `t`
extends in exactly one way to an `L∞`-morphism from `s'` to `t'`. -/
theorem existsUnique_homExtends (compat : ∀ a f, D' a (φ f) = φ (D a f))
    (indep : LinearIndependent R D) (comm : ∀ a b, ⁅D a, D b⁆ = 0)
    (comm' : ∀ a b, ⁅D' a, D' b⁆ = 0) (hs : F.IsAlgebroid (D ∘ e₀.symm) s)
    (ht : G.IsAlgebroid (D ∘ e₁.symm) t) (hs' : (F.baseChange φ).IsAlgebroid (D' ∘ e₀.symm) s')
    (ht' : (G.baseChange φ).IsAlgebroid (D' ∘ e₁.symm) t') (hss' : F.Extends φ s s')
    (htt' : G.Extends φ t t') (Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    ∃! Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid, HomExtends Φ Φ' :=
  existsUnique_hom_over (isBaseChange_totalMap F φ) hss' htt'
    (isStrictHomOver_spanMap compat indep comm comm').map_mem
    (hs.isStrictHom _ (lie_mem_span comm) anchor_mem_span)
    (ht.isStrictHom _ (lie_mem_span comm) anchor_mem_span)
    (hs'.isStrictHom ⊤ (fun _ _ _ _ ↦ Submodule.mem_top) fun _ ↦ Submodule.mem_top)
    (ht'.isStrictHom ⊤ (fun _ _ _ _ ↦ Submodule.mem_top) fun _ ↦ Submodule.mem_top)
    (anchor_totalMap_eq_spanMap indep) (anchor_totalMap_eq_spanMap indep)
    (LInfAlgebroid.eq_zero_of_ofDerivations_Q _ (lie_mem_span comm)) Φ

/-- **Restriction of `L∞`-morphisms.** Let `φ` be injective, and let `s'` and `t'` be the extensions
of `s` and `t` to `R'`. Every `L∞`-morphism from `s'` to `t'` whose values on the words in the
elements over `R` are elements over `R` is the extension of an `L∞`-morphism from `s` to `t`. -/
theorem exists_homExtends_of_mem_range (hφ : Function.Injective φ) (hss' : F.Extends φ s s')
    (htt' : G.Extends φ t t') (Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid)
    (range : ∀ c, Φ'.F (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) ∈
      LinearMap.range (G.totalMap φ)) :
    ∃ Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid, HomExtends Φ Φ' :=
  exists_hom_restrict (φ := ofCommHom φ) hφ (totalMap_injective hφ G) hss' htt' Φ' range

end Extension

/-! ### Homotopies of weight zero -/

section Homotopies

variable {k R R' : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {φ : R →ₐ[k] R'} {n : ℕ} {F G : FreeComplex R}
  {D : Fin n → Derivation k R R} {D' : Fin n → Derivation k R' R'}
  {e₀ : Fin n ≃ Fin (F.rank 0)} {e₁ : Fin n ≃ Fin (G.rank 0)}
  {s : LInfAlgebroid (F.gradedModule k)} {t : LInfAlgebroid (G.gradedModule k)}
  {s' : LInfAlgebroid ((F.baseChange φ).gradedModule k)}
  {t' : LInfAlgebroid ((G.baseChange φ).gradedModule k)}

/-- **Extension of scalars for homotopies of weight zero between complexes.** In the situation of
`existsUnique_homExtends` let `Φ₀'` and `Φ₁'` be the extensions of two `L∞`-morphisms `Φ₀` and `Φ₁`
that are homotopic with weight zero. Then `Φ₀'` and `Φ₁'` are homotopic with weight zero. The
elements of given weight over `R'` are the images of those over `R`. -/
theorem weightZeroHomotopic_of_homExtends (compat : ∀ a f, D' a (φ f) = φ (D a f))
    (indep : LinearIndependent R D) (comm : ∀ a b, ⁅D a, D b⁆ = 0)
    (comm' : ∀ a b, ⁅D' a, D' b⁆ = 0) (hs : F.IsAlgebroid (D ∘ e₀.symm) s)
    (ht : G.IsAlgebroid (D ∘ e₁.symm) t) (hs' : (F.baseChange φ).IsAlgebroid (D' ∘ e₀.symm) s')
    (ht' : (G.baseChange φ).IsAlgebroid (D' ∘ e₁.symm) t') (hss' : F.Extends φ s s')
    (htt' : G.Extends φ t t') (hF : ∀ i, F.d i * F.d (i + 1) = 0)
    (hG : ∀ i, G.d i * G.d (i + 1) = 0)
    {𝒰 : ℤ → Submodule k F.Total} [Decomposition 𝒰] (h𝒰 : Compatible (F.gradedModule k).gr 𝒰)
    {𝒱 : ℤ → Submodule k G.Total} {Φ₀ Φ₁ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid}
    (H : WeightZeroHomotopic (𝓦 := F.dgModule k hF) (𝓦' := G.dgModule k hG) 𝒰 𝒱 hs.differential
      ht.differential Φ₀ Φ₁)
    {Φ₀' Φ₁' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid} (h₀ : HomExtends Φ₀ Φ₀')
    (h₁ : HomExtends Φ₁ Φ₁') :
    WeightZeroHomotopic (𝓦 := (F.baseChange φ).dgModule k (baseChange_d_mul_d hF))
      (𝓦' := (G.baseChange φ).dgModule k (baseChange_d_mul_d hG))
      (fun d ↦ (𝒰 d).map (F.totalMap φ)) (fun d ↦ (𝒱 d).map (G.totalMap φ)) hs'.differential
      ht'.differential Φ₀' Φ₁' :=
  WeightZeroHomotopic.of_extends (𝓦 := F.dgModule k hF) (𝓜 := G.dgModule k hG)
    (𝓦' := (F.baseChange φ).dgModule k (baseChange_d_mul_d hF))
    (𝓜' := (G.baseChange φ).dgModule k (baseChange_d_mul_d hG))
    (isBaseChange_totalMap F φ) hss' htt' (isStrictHomOver_spanMap compat indep comm comm')
    (hs.isStrictHom _ (lie_mem_span comm) anchor_mem_span)
    (ht.isStrictHom _ (lie_mem_span comm) anchor_mem_span)
    (hs'.isStrictHom ⊤ (fun _ _ _ _ ↦ Submodule.mem_top) fun _ ↦ Submodule.mem_top)
    (ht'.isStrictHom ⊤ (fun _ _ _ _ ↦ Submodule.mem_top) fun _ ↦ Submodule.mem_top)
    (anchor_totalMap_eq_spanMap indep) (anchor_totalMap_eq_spanMap indep)
    (LInfAlgebroid.ofDerivations_q_ι _ (lie_mem_span comm))
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top)
    (LInfAlgebroid.eq_zero_of_ofDerivations_Q _ (lie_mem_span comm)) h𝒰 H h₀ h₁

/-- **Extension of scalars for the spaces of morphisms of weight zero between complexes.** In the
situation of `existsUnique_homExtends` let `φ` be injective. Then the space of the `L∞`-morphisms of
weight zero from `s` to `t` is isomorphic to the space of those from `s'` to `t'`. The elements of
given weight over `R'` are the images of those over `R`. -/
theorem nonempty_weightZeroMaps_iso (hφ : Function.Injective φ)
    (compat : ∀ a f, D' a (φ f) = φ (D a f)) (indep : LinearIndependent R D)
    (comm : ∀ a b, ⁅D a, D b⁆ = 0) (comm' : ∀ a b, ⁅D' a, D' b⁆ = 0)
    (hs : F.IsAlgebroid (D ∘ e₀.symm) s) (ht : G.IsAlgebroid (D ∘ e₁.symm) t)
    (hs' : (F.baseChange φ).IsAlgebroid (D' ∘ e₀.symm) s')
    (ht' : (G.baseChange φ).IsAlgebroid (D' ∘ e₁.symm) t') (hss' : F.Extends φ s s')
    (htt' : G.Extends φ t t') (hF : ∀ i, F.d i * F.d (i + 1) = 0)
    (hG : ∀ i, G.d i * G.d (i + 1) = 0)
    {𝒰 : ℤ → Submodule k F.Total} [Decomposition 𝒰] (h𝒰 : Compatible (F.gradedModule k).gr 𝒰)
    (𝒱 : ℤ → Submodule k G.Total) :
    Nonempty ((weightZeroMaps (𝓦 := F.dgModule k hF) (𝓦' := G.dgModule k hG) 𝒰 𝒱 hs.differential
        ht.differential h𝒰.symm : SSet.{0}) ≅
      weightZeroMaps (𝓦 := (F.baseChange φ).dgModule k (baseChange_d_mul_d hF))
        (𝓦' := (G.baseChange φ).dgModule k (baseChange_d_mul_d hG))
        (fun d ↦ (𝒰 d).map (F.totalMap φ)) (fun d ↦ (𝒱 d).map (G.totalMap φ)) hs'.differential
        ht'.differential (h𝒰.symm.map (isBaseChange_totalMap F φ).map_mem)) :=
  Resolution.nonempty_weightZeroMaps_iso (𝓦 := F.dgModule k hF) (𝓜 := G.dgModule k hG)
    (𝓦' := (F.baseChange φ).dgModule k (baseChange_d_mul_d hF))
    (𝓜' := (G.baseChange φ).dgModule k (baseChange_d_mul_d hG))
    (φ := ofCommHom φ) hφ (totalMap_injective hφ G) (spanMap_injective hφ compat indep)
    (isBaseChange_totalMap F φ) hss' htt' (isStrictHomOver_spanMap compat indep comm comm')
    (hs.isStrictHom _ (lie_mem_span comm) anchor_mem_span)
    (ht.isStrictHom _ (lie_mem_span comm) anchor_mem_span)
    (hs'.isStrictHom ⊤ (fun _ _ _ _ ↦ Submodule.mem_top) fun _ ↦ Submodule.mem_top)
    (ht'.isStrictHom ⊤ (fun _ _ _ _ ↦ Submodule.mem_top) fun _ ↦ Submodule.mem_top)
    (anchor_totalMap_eq_spanMap indep) (anchor_totalMap_eq_spanMap indep)
    (LInfAlgebroid.ofDerivations_q_ι _ (lie_mem_span comm))
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top)
    (LInfAlgebroid.eq_zero_of_ofDerivations_Q _ (lie_mem_span comm))
    (LInfAlgebroid.eq_zero_of_ofDerivations_Q ⊤ fun _ _ _ _ ↦ Submodule.mem_top) h𝒰 𝒱

end Homotopies

/-! ### The weights of operations over an extension of the polynomial ring -/

section Coefficients

variable {k S R' : Type} [CommRing k] [CommRing S] [Algebra k S] [CommRing R'] [Algebra k R']
  {c : ℕ} {φ : MvPolynomial (Fin c) S →ₐ[k] R'} {F F' : FreeComplex (MvPolynomial (Fin c) S)}
  {w : ∀ i, Fin (F.rank i) → ℤ} {w' : ∀ i, Fin (F'.rank i) → ℤ}

/-- The elements over `R'` that come from elements of weight `d` are those whose coefficients are
the images of homogeneous polynomials: the coefficient of a frame element of weight `w` comes from a
polynomial of degree `d - w`. -/
theorem mem_map_weightPart {d : ℤ} {x : (F.baseChange φ).Total} :
    x ∈ (F.weightPart w k d).map (F.totalMap φ) ↔
      ∀ (i : ℕ) (b : Fin (F.rank (i + 1))),
        ∃ P ∈ polyPiece k S c (d - w (i + 1) b), x i b = φ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i b
    exact ⟨y i b, fun l hl ↦ mem_weightPart.1 hy i b l hl, rfl⟩
  · intro h
    choose P hP hx using h
    exact ⟨P, mem_weightPart.2 fun i b l hl ↦ hP i b l hl,
      funext fun i ↦ funext fun b ↦ (hx i b).symm⟩

/-- If the coefficients of a multilinear operation on frame elements are the images of homogeneous
polynomials of the degrees that are given by the weights and by `v`, then the operation raises the
total weight of words by `v`. -/
private theorem mem_map_of_frame {D : ℤ} {c₀ : GSym (F.gradedModule k).gr}
    (hc : WeightedWord (F.gradedModule k).gr (F.weightPart w k) D c₀) {m v : ℤ}
    {f : GSym ((F.baseChange φ).gradedModule k).gr →ₗ[k] (F'.baseChange φ).Total}
    (hf : IsLin ((F.baseChange φ).gradedModule k) m f)
    (h : ∀ (n : ℕ) (x : Fin n → Σ i, Fin (F.rank (i + 1))),
      nary ((F.baseChange φ).gradedModule k).gr f
        (fun j ↦ (F.baseChange φ).frameElement (x j)) ∈
      (F'.weightPart w' k (∑ j, w ((x j).1 + 1) (x j).2 + v)).map (F'.totalMap φ)) :
    f (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c₀) ∈
      (F'.weightPart w' k (D + v)).map (F'.totalMap φ) := by
  induction hc generalizing m v f with
  | one => simpa [nary] using h 0 Fin.elim0
  | @cons i d D x c₀ hx hx' hc ih =>
    rw [GSym.map_ι_mul, ← F.sum_smul_frameElement x]
    simp only [map_sum, Finset.sum_mul]
    refine sum_mem fun i _ ↦ sum_mem fun b _ ↦ ?_
    let y : Σ i, Fin (F.rank (i + 1)) := ⟨i, b⟩
    have e : F.totalMap φ (x i b • F.frameElement y) =
        φ (x i b) • (F.baseChange φ).frameElement y :=
      ((isBaseChange_totalMap F φ).map_smul _ _).trans
        (congrArg (φ (x i b) • ·) (F.frameElement_baseChange φ y).symm)
    rw [e, hf (Cdga.mem_ofComm_gr.2 (.inl rfl)), mul_zero, Int.negOnePow_zero, one_smul]
    obtain ⟨z, hz, hz'⟩ := ih (v := w (i + 1) b + v)
      (hf.curry (frameElement_mem_gr (F := F.baseChange φ) y)) fun n z ↦ by
        have h' := h (n + 1) (Fin.cons y z)
        have e' : ∑ j, w ((Fin.cons (α := fun _ ↦ Σ i, Fin (F.rank (i + 1))) y z j).1 + 1)
            (Fin.cons (α := fun _ ↦ Σ i, Fin (F.rank (i + 1))) y z j).2 =
              w (i + 1) b + ∑ j, w ((z j).1 + 1) (z j).2 := Fin.sum_univ_succ _
        rw [e', add_comm (w (i + 1) b), add_assoc] at h'
        simpa [nary, List.ofFn_succ] using h'
    have hP : x i b ∈ polyPiece k S c (d - w (i + 1) b) := fun l hl ↦ mem_weightPart.1 hx' i b l hl
    refine ⟨x i b • z, ?_, ?_⟩
    · have := (F'.isWeightedModule_weightPart w').smul_mem hP hz
      rwa [show d - w (i + 1) b + (D + (w (i + 1) b + v)) = d + D + v by ring] at this
    · refine ((isBaseChange_totalMap F' φ).map_smul _ _).trans ?_
      exact congrArg (φ (x i b) • ·) hz'

/-- **The weight of an operation over an extension of the polynomial ring.** Let `φ` be a
homomorphism from the polynomial ring to an algebra `R'`, and let the elements of given weight over
`R'` be the images of those over the polynomials. A multilinear operation on the complexes over `R'`
has the weight `v` if and only if its coefficients on frame elements are the images of homogeneous
polynomials of the degrees `v + ∑ w - w'`, where the sum is over the weights of the inputs and `w'`
is the weight of the frame element in the value. -/
theorem hasWeight_map_iff {m v : ℤ}
    {f : GSym ((F.baseChange φ).gradedModule k).gr →ₗ[k] (F'.baseChange φ).Total}
    (hf : IsLin ((F.baseChange φ).gradedModule k) m f) :
    HasWeight ((F.baseChange φ).gradedModule k).gr (fun d ↦ (F.weightPart w k d).map (F.totalMap φ))
        (fun d ↦ (F'.weightPart w' k d).map (F'.totalMap φ)) v f ↔
      ∀ (n : ℕ) (x : Fin n → Σ i, Fin (F.rank (i + 1))) (i : ℕ) (b : Fin (F'.rank (i + 1))),
        ∃ P ∈ polyPiece k S c (v + ∑ j, w ((x j).1 + 1) (x j).2 - w' (i + 1) b),
          nary ((F.baseChange φ).gradedModule k).gr f
            (fun j ↦ (F.baseChange φ).frameElement (x j)) i b = φ P := by
  have hj := isBaseChange_totalMap F φ
  have key {n : ℕ} (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
      nary ((F.baseChange φ).gradedModule k).gr f
          (fun j ↦ (F.baseChange φ).frameElement (x j)) ∈
        (F'.weightPart w' k (∑ j, w ((x j).1 + 1) (x j).2 + v)).map (F'.totalMap φ) ↔
      ∀ (i : ℕ) (b : Fin (F'.rank (i + 1))),
        ∃ P ∈ polyPiece k S c (v + ∑ j, w ((x j).1 + 1) (x j).2 - w' (i + 1) b),
          nary ((F.baseChange φ).gradedModule k).gr f
            (fun j ↦ (F.baseChange φ).frameElement (x j)) i b = φ P := by
    rw [add_comm]
    exact mem_map_weightPart
  refine ⟨fun h n x ↦ (key x).1 ?_, fun h D c' hc' ↦ ?_⟩
  · have hx := map_mem_wordWeight (𝒱 := fun d ↦ (F.weightPart w k d).map (F.totalMap φ)) hj.map_mem
      (fun _ _ hx ↦ Submodule.mem_map_of_mem hx) (prod_frameElement_mem_wordWeight (w := w) x)
    have e : GSym.map (F.totalMap φ) hj.map_mem
        (List.ofFn fun j ↦ ι (F.gradedModule k).gr (F.frameElement (x j))).prod =
        (List.ofFn fun j ↦ ι ((F.baseChange φ).gradedModule k).gr
          ((F.baseChange φ).frameElement (x j))).prod := by
      rw [map_list_prod, List.map_ofFn]
      refine congrArg (fun g ↦ (List.ofFn g).prod) (funext fun j ↦ ?_)
      exact (GSym.map_ι _ _ _).trans (congrArg _ (F.frameElement_baseChange φ (x j)).symm)
    rw [e] at hx
    exact h _ _ hx
  · obtain ⟨c₀, hc₀, rfl⟩ := wordWeight_map_le (F.compatible_weightPart w) hj.map_mem D hc'
    have le : wordWeight (F.gradedModule k).gr (F.weightPart w k) D ≤
        ((F'.weightPart w' k (D + v)).map (F'.totalMap φ)).comap
          (f ∘ₗ (GSym.map (F.totalMap φ) hj.map_mem).toLinearMap) :=
      Submodule.span_le.2 fun c₀ hc₀ ↦ mem_map_of_frame hc₀ hf fun n x ↦ (key x).2 (h n x)
    exact le hc₀

end Coefficients

end FreeComplex

end Resolution
