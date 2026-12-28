module

public import HolFol.Filling
public import HolFol.Forms
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Contractibility of the spaces of structures and of comparisons

This is the algebraic form of Theorem `thm:adapted-independence`. The `n`-simplices of
`HolFol.structSSet` are the structures of an `L∞`-algebroid on `Ω (Δ ^ n) ⊗ 𝓦` whose unary bracket
is the differential of `Ω (Δ ^ n) ⊗ 𝓦` and for which `1 ⊗ p` is a strict morphism, and the
`n`-simplices of `HolFol.homSSet` are the `L∞`-morphisms over `𝓜` between the scalar extensions of
two structures. Here `Ω (Δ ^ n)` is the algebra of polynomial forms. We prove that every map from
the boundary of a simplex to these simplicial sets extends to the simplex. Such a simplicial set is
a contractible Kan complex; for `n = 0` the statement says that it is not empty.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial Opposite

/-- Every map from the boundary of a simplex extends to the simplex. -/
def IsContractibleKan (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (β : (∂Δ[n] : SSet.{u}) ⟶ X), ∃ σ : Δ[n] ⟶ X, ∂Δ[n].ι ≫ σ = β

/-- The extension property is the right lifting property of the map to the point with respect to the
inclusions of the boundaries, that is, this map is a trivial Kan fibration. -/
theorem IsContractibleKan.rlp {X : SSet.{u}} (hX : IsContractibleKan X) {P : SSet.{u}}
    (hP : Limits.IsTerminal P) : SSet.modelCategoryQuillen.I.rlp (hP.from X) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hX n f
  exact ⟨⟨{ l := σ, fac_left := hσ, fac_right := hP.hom_ext _ _ }⟩⟩

/-- A simplicial set has the extension property as soon as it has a vertex and every family of
simplices on the faces of a simplex which agree on the common faces comes from a simplex. -/
theorem isContractibleKan_of_faces {X : SSet.{u}} (h₀ : Nonempty (X _⦋0⦌))
    (h : ∀ (n : ℕ) (t : Fin (n + 2) → X _⦋n⦌),
      (∀ i j, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
        f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j → X.map f.op (t i) = X.map g.op (t j)) →
      ∃ s : X _⦋n + 1⦌, ∀ i, X.map (SimplexCategory.δ i).op s = t i) : IsContractibleKan X := by
  intro n β
  obtain _ | n := n
  · obtain ⟨x⟩ := h₀
    exact ⟨SSet.yonedaEquiv.symm x, SSet.boundary.hom_ext₀⟩
  · obtain ⟨s, hs⟩ := h n (fun i ↦ SSet.yonedaEquiv (SSet.boundary.ι i ≫ β)) fun i j a f g hfg ↦ by
      have key : SSet.stdSimplex.map f ≫ SSet.boundary.ι i =
          SSet.stdSimplex.map g ≫ SSet.boundary.ι j := by
        rw [← cancel_mono ∂Δ[n + 1].ι, Category.assoc, Category.assoc, SSet.boundary.ι_ι,
          SSet.boundary.ι_ι]
        exact (SSet.stdSimplex.map_comp _ _).symm.trans
          ((congrArg SSet.stdSimplex.map hfg).trans (SSet.stdSimplex.map_comp _ _))
      rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← Category.assoc,
        ← Category.assoc, key]
    refine ⟨SSet.yonedaEquiv.symm s, SSet.boundary.hom_ext fun i ↦ ?_⟩
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_eq]
    exact hs i

variable {k A W W' M : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The simplicial set of structures of an `L∞`-algebroid on `𝓦` with the given differential for
which `p` is a strict morphism to `ℓ`. -/
noncomputable def structSSet (𝓦 : DGModule 𝓐 W) {𝓜 : DGModule 𝓐 M} (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) (p : W →ₗ[A] M) : SSet.{u} where
  obj a := StructOver (formCdga k a.unop.len) 𝓦 ℓ hℓ p
  map f := ↾fun s ↦ s.map (formPullback k f.unop)
  map_id a := by
    ext s
    exact (congrArg s.map (formPullback_id k a.unop)).trans s.map_id
  map_comp f g := by
    ext s
    exact (congrArg s.map (formPullback_comp k g.unop f.unop)).trans (s.map_comp _ _)

/-- The simplicial set of comparisons: `L∞`-morphisms from `s` to `s'` over `𝓜`. -/
noncomputable def homSSet {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    {ℓ : LInfAlgebroid 𝓜.toGrModule} {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p') : SSet.{u} where
  obj a := HomOver (formCdga k a.unop.len) s hs s' hs' 𝓜 p p'
  map f := ↾fun F ↦ (HomOver.exists_map hp hp' (formPullback k f.unop) F).choose
  map_id a := by
    ext F
    refine HomOver.eq_of_bmapS (HomOver.exists_map hp hp' (formPullback k (𝟙 a.unop)) F).choose_spec
      fun z ↦ ?_
    rw [formPullback_id, ParamExt.bmapS_id, bmap_id]
    rfl
  map_comp f g := by
    ext F
    refine HomOver.eq_of_bmapS
      (HomOver.exists_map hp hp' (formPullback k (g.unop ≫ f.unop)) F).choose_spec fun z ↦ ?_
    rw [formPullback_comp, ParamExt.bmapS_comp, bmap_comp,
      ← (HomOver.exists_map hp hp' (formPullback k f.unop) F).choose_spec z]
    exact (HomOver.exists_map hp hp' (formPullback k g.unop) _).choose_spec _

/-- The restriction of a comparison along a map of simplices commutes with the pullback of forms. -/
theorem homSSet_map_spec {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    {ℓ : LInfAlgebroid 𝓜.toGrModule} {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p') {a b : SimplexCategory}
    (f : a ⟶ b) (F : HomOver (formCdga k b.len) s hs s' hs' 𝓜 p p')
    (z : GSym (𝓦.tensor (formCdga k b.len)).gr) :
    (HomOver.F (𝓑 := formCdga k a.len) ((homSSet hs hs' hp hp').map f.op F)).F
        (bmapS 𝓦.toGrModule (formPullback k f) z) =
      bmap 𝓦'.toGrModule (formPullback k f) (F.F.F z) :=
  (HomOver.exists_map hp hp' (formPullback k f) F).choose_spec z

/-- **Contractibility of the space of structures**, in the form with an acyclic kernel. -/
theorem isContractibleKan_structSSet (h𝓐 : 𝓐.IsNonneg) {𝓦 : DGModule 𝓐 W}
    (𝓔 : DualBasis 𝓦.toGrModule) (h𝓔 : 𝓔.Bounded) {𝓜 : DGModule 𝓐 M}
    (ℓ : LInfAlgebroid 𝓜.toGrModule) (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) (p : W →ₗ[A] M)
    (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (hp' : Function.Surjective p)
    (hd : ∀ x, p (𝓦.d x) = 𝓜.d (p x)) {𝓝 : FilModule 𝓐 W} (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) :
    IsContractibleKan (structSSet 𝓦 ℓ hℓ p) := by
  have hb := formCdga_bounded k (isUnit_iff_ne_zero.2 two_ne_zero)
  refine isContractibleKan_of_faces ?_ fun n t ht ↦ ?_
  · obtain ⟨s, -⟩ := StructOver.exists_lift (hℓ := hℓ) (I := PEmpty.{1})
      (𝓑' := fun _ ↦ formCdga k 0) h𝓐 (formCdga_isNonneg k 0) (hb 0) 𝓔 h𝓔 hp hp' hd h𝓝
      (fun i ↦ i.elim) (fun i ↦ i.elim) fun _ ↦ ⟨0, fun i ↦ i.elim⟩
    exact ⟨s⟩
  · refine StructOver.exists_lift (hℓ := hℓ) (𝓑' := fun _ ↦ formCdga k n) h𝓐
      (formCdga_isNonneg k (n + 1)) (hb (n + 1)) 𝓔 h𝓔 hp hp' hd h𝓝
      (fun i ↦ formPullback k (SimplexCategory.δ i)) t fun z ↦
        exists_form_extension 𝓦.toGrModule _ fun i j a f g hfg ↦ ?_
    have key (i) (f : a ⟶ ⦋n⦌) := StructOver.map_spec (formPullback k f) (t i)
      (bmapS 𝓦.toGrModule (formPullback k (SimplexCategory.δ i)) z)
    have hw (i) (f : a ⟶ ⦋n⦌) := ParamExt.bmapS_comp 𝓦.toGrModule (formPullback k f)
      (formPullback k (SimplexCategory.δ i)) z
    have ht' : (t i).map (formPullback k f) = (t j).map (formPullback k g) := ht i j a f g hfg
    refine (key i f).symm.trans (Eq.trans ?_ (key j g))
    rw [ht', ← hw, ← hw, ← formPullback_comp, ← formPullback_comp, hfg]

/-- **Contractibility of the space of comparisons**, in the form with an acyclic kernel. -/
theorem isContractibleKan_homSSet (h𝓐 : 𝓐.IsNonneg) {𝓦 : DGModule 𝓐 W}
    (𝓔 : DualBasis 𝓦.toGrModule) (h𝓔 : 𝓔.Bounded) {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    {ℓ : LInfAlgebroid 𝓜.toGrModule} (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) {p : W →ₗ[A] M}
    {p' : W' →ₗ[A] M} (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p')
    (hp'' : Function.Surjective p') {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p' 𝓝) :
    IsContractibleKan (homSSet hs hs' hp hp') := by
  have hb := formCdga_bounded k (isUnit_iff_ne_zero.2 two_ne_zero)
  refine isContractibleKan_of_faces ?_ fun n t ht ↦ ?_
  · obtain ⟨F, -⟩ := HomOver.exists_lift (hs := hs) (hs' := hs') (I := PEmpty.{1})
      (𝓑' := fun _ ↦ formCdga k 0) h𝓐 (formCdga_isNonneg k 0) (hb 0) 𝓔 h𝓔 hℓ hp hp' hp'' h𝓝
      (fun i ↦ i.elim) (fun i ↦ i.elim) fun _ ↦ ⟨0, fun i ↦ i.elim⟩
    exact ⟨F⟩
  · obtain ⟨F, hF⟩ := HomOver.exists_lift (hs := hs) (hs' := hs') (𝓑' := fun _ ↦ formCdga k n) h𝓐
      (formCdga_isNonneg k (n + 1)) (hb (n + 1)) 𝓔 h𝓔 hℓ hp hp' hp'' h𝓝
      (fun i ↦ formPullback k (SimplexCategory.δ i)) t fun z ↦
        exists_form_extension 𝓦'.toGrModule _ fun i j a f g hfg ↦ by
          have key (i) (f : a ⟶ ⦋n⦌) := homSSet_map_spec hs hs' hp hp' f (t i)
            (bmapS 𝓦.toGrModule (formPullback k (SimplexCategory.δ i)) z)
          have hw (i) (f : a ⟶ ⦋n⦌) := ParamExt.bmapS_comp 𝓦.toGrModule (formPullback k f)
            (formPullback k (SimplexCategory.δ i)) z
          refine (key i f).symm.trans (Eq.trans ?_ (key j g))
          rw [ht i j a f g hfg, ← hw, ← hw, ← formPullback_comp, ← formPullback_comp, hfg]
    exact ⟨F, fun i ↦ HomOver.eq_of_bmapS
      (homSSet_map_spec hs hs' hp hp' (SimplexCategory.δ i) F) (hF i)⟩

section Adapted

variable {A₀ : Type u} [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable [Module A₀ W] [IsScalarTower A₀ A W] [Module A₀ W'] [IsScalarTower A₀ A W']
variable [Module A₀ M] [IsScalarTower A₀ A M]
variable {V V' L₀ L₀' : Type u} [AddCommGroup V] [Module A₀ V] [AddCommGroup V'] [Module A₀ V']
variable [AddCommGroup L₀] [Module A₀ L₀] [AddCommGroup L₀'] [Module A₀ L₀']

/-- **Weak contractibility of the structures** (Theorem `thm:adapted-independence`, first part). For
an adapted resolution `p : 𝓦 → 𝓜` of an `L∞`-algebroid, the simplicial set of structures on `𝓦` with
the given differential for which `p` is a strict morphism is a contractible Kan complex. -/
theorem AdaptedResolution.isContractibleKan_structSSet (h : 𝓐.IsFormAlgebra A₀) {t : ℤ}
    {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M} (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓜)
    (ℓ : LInfAlgebroid 𝓜.toGrModule) (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) :
    IsContractibleKan (structSSet 𝓦 ℓ hℓ R.p) := by
  obtain ⟨𝓔, h𝓔⟩ := R.exists_bounded_dualBasis h
  obtain ⟨𝓝, h𝓝⟩ := R.exists_isAcyclicKernel h
  exact HolFol.isContractibleKan_structSSet h.isNonneg 𝓔 h𝓔 ℓ hℓ R.p R.p_mem
    R.p_surjective R.p_d h𝓝

/-- **Weak contractibility of the comparisons** (Theorem `thm:adapted-independence`, second part).
For two adapted resolutions of the same `L∞`-algebroid with structures for which the resolutions are
strict morphisms, the simplicial set of `L∞`-morphisms between them over `𝓜` is a contractible Kan
complex. -/
theorem AdaptedResolution.isContractibleKan_homSSet (h : 𝓐.IsFormAlgebra A₀) {t t' : ℤ}
    {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
    (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓜) (R' : AdaptedResolution A₀ V' L₀' t' 𝓦' 𝓜)
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    {ℓ : LInfAlgebroid 𝓜.toGrModule} (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid R.p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid R'.p) :
    IsContractibleKan (homSSet hs hs' hp hp') := by
  obtain ⟨𝓔, h𝓔⟩ := R.exists_bounded_dualBasis h
  obtain ⟨𝓝, h𝓝⟩ := R'.exists_isAcyclicKernel h
  exact HolFol.isContractibleKan_homSSet h.isNonneg 𝓔 h𝓔 hs hs' hℓ hp hp'
    R'.p_surjective h𝓝

end Adapted

end HolFol
