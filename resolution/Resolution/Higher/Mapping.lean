module

public import HolFol.InjectiveAnchor
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Resolution.Higher.Parameters

/-!
# The space of `L∞`-morphisms of weight zero

The `n`-simplices of the mapping space `mapSSet hs hs'` of two `L∞`-algebroids are the
`L∞`-morphisms between the scalar extensions to the polynomial forms on the `n`-simplex. If the
modules have weights, then the simplices whose Taylor coefficients have weight zero form a
simplicial subset `weightZeroMaps`; the coordinates of the simplex and their differentials have the
weight zero. Its vertices are the `L∞`-morphisms of weight zero, and its edges are the homotopies of
weight zero between them (`WeightZeroHomotopic`, `weightZeroHomotopic_iff_nonempty_edge`).

Let two structures with compatible weights be strict over a common target in which an element with
zero anchor is zero, and let the kernel of the second projection be acyclic. Then the space of
morphisms of weight zero is a contractible Kan complex
(`IsWeightedOver.isContractibleKan_weightZeroMaps`). In particular there is a morphism of weight
zero, and any two morphisms of weight zero are homotopic with weight zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum HolFol HolFol.GSym TensorProduct Simplicial Opposite

universe u

namespace Resolution

/-! ### Compositions and identities -/

section Composition

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W']
  {W'' : Type*} [AddCommGroup W''] [Module k W''] [Module A W''] [IsScalarTower k A W'']
  {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'} {𝓦'' : GrModule 𝓐 W''}
  {s : PreLInfAlgebroid 𝓦} {s' : PreLInfAlgebroid 𝓦'} {s'' : PreLInfAlgebroid 𝓦''}
  {𝒰 : ℤ → Submodule k W} {𝒰' : ℤ → Submodule k W'} [Decomposition 𝒰']
  {𝒰'' : ℤ → Submodule k W''}

/-- The composition of `L∞`-morphisms of weight zero has weight zero. -/
theorem HasWeight.comp_hom (h : Compatible 𝓦'.gr 𝒰') {G : LInfHom s' s''} {F : LInfHom s s'}
    (hG : HasWeight 𝓦'.gr 𝒰' 𝒰'' 0 G.F) (hF : HasWeight 𝓦.gr 𝒰 𝒰' 0 F.F) :
    HasWeight 𝓦.gr 𝒰 𝒰'' 0 (G.comp F).F :=
  hG.comp (hF.expo h F.F_one)

/-- The identity has weight zero. -/
theorem hasWeight_id [IsScalarTower k A W] (s : PreLInfAlgebroid 𝓦) (𝒰 : ℤ → Submodule k W) :
    HasWeight 𝓦.gr 𝒰 𝒰 0 (LInfHom.id s).F := fun D c hc ↦ by
  rw [LInfHom.id_F, add_zero]
  exact letter_mem_of_mem_wordWeight hc

end Composition

/-! ### The space of morphisms of weight zero -/

section Space

variable {k A W W' : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
  {𝒰 : ℤ → Submodule k W} {𝒰' : ℤ → Submodule k W'} {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
  {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
  {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)

variable (𝒰 𝒰') in
/-- The simplicial subset of the mapping space that consists of the simplices of weight zero: the
`n`-simplices are the `L∞`-morphisms between the scalar extensions to the polynomial forms on the
`n`-simplex all of whose Taylor coefficients have weight zero. The forms on the simplex have the
weight zero. The components of given degree of an element of weight `d` of `𝓦` must have the weight
`d`. -/
def weightZeroMaps (h : Compatible 𝒰 𝓦.gr) : (mapSSet hs hs').Subcomplex where
  obj a := {F | HasWeight (𝓦.tensor (formCdga k a.unop.len)).gr
    (tensorWeight (formCdga k a.unop.len) 𝓦.toGrModule 𝒰)
    (tensorWeight (formCdga k a.unop.len) 𝓦'.toGrModule 𝒰') 0 (LInfHom.F F)}
  map f _ hF := HasWeight.map h (formPullback k f.unop) hF

variable (𝒰 𝒰') in
/-- **Homotopies of weight zero.** Two `L∞`-morphisms `F₀` and `F₁` from `s` to `s'` are homotopic
with weight zero if there is an `L∞`-morphism `H` between the scalar extensions to the polynomial
forms on the interval with the following properties. All its Taylor coefficients have weight zero,
where the coordinate `t` of the interval and its differential have the weight zero. The restrictions
of `H` to the two endpoints of the interval are `F₀` and `F₁`: on the words of `𝓦` the values of `H`
restrict to those of `F₀` and of `F₁`. -/
def WeightZeroHomotopic (F₀ F₁ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) : Prop :=
  ∃ H : LInfHom (s.tensor (formCdga k 1) hs).toPreLInfAlgebroid
      (s'.tensor (formCdga k 1) hs').toPreLInfAlgebroid,
    HasWeight (𝓦.tensor (formCdga k 1)).gr (tensorWeight (formCdga k 1) 𝓦.toGrModule 𝒰)
      (tensorWeight (formCdga k 1) 𝓦'.toGrModule 𝒰') 0 H.F ∧
    (∀ c, bmap 𝓦'.toGrModule (formPullback k (SimplexCategory.δ (1 : Fin 2)))
        (H.F (incS (formCdga k 1) 𝓦.toGrModule c)) =
      tmk (formCdga k 0) 𝓦'.toGrModule 1 (F₀.F c)) ∧
    ∀ c, bmap 𝓦'.toGrModule (formPullback k (SimplexCategory.δ (0 : Fin 2)))
        (H.F (incS (formCdga k 1) 𝓦.toGrModule c)) =
      tmk (formCdga k 0) 𝓦'.toGrModule 1 (F₁.F c)

variable {hs hs'}

/-- The restriction of a family `H` of morphisms to a vertex `ψ` of the simplex is the morphism `F`
if and only if the values of `H` on the words of `𝓦` restrict to those of `F`. -/
theorem map_eq_baseEquiv_iff {n : ℕ} {ψ : CdgaHom (formCdga k n) (formCdga k 0)}
    {H : LInfHom (s.tensor (formCdga k n) hs).toPreLInfAlgebroid
      (s'.tensor (formCdga k n) hs').toPreLInfAlgebroid}
    {F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid} :
    H.map ψ = LInfHom.baseEquiv hs hs' (bijective_algebraMap_form_zero k) F ↔
      ∀ c, bmap 𝓦'.toGrModule ψ (H.F (incS (formCdga k n) 𝓦.toGrModule c)) =
        tmk (formCdga k 0) 𝓦'.toGrModule 1 (F.F c) := by
  have e (c) : (H.map ψ).F (incS (formCdga k 0) 𝓦.toGrModule c) =
      bmap 𝓦'.toGrModule ψ (H.F (incS (formCdga k n) 𝓦.toGrModule c)) := by
    rw [← H.map_spec]
    exact congrArg _ (bmapS_incS _ c).symm
  refine ⟨fun hH c ↦ ?_, fun hH ↦ LInfHom.ext_incS fun c ↦ ?_⟩
  · rw [← e, hH, LInfHom.baseEquiv_incS]
  · rw [e, hH, LInfHom.baseEquiv_incS]

/-- The vertex of the mapping space that belongs to an `L∞`-morphism of weight zero has weight
zero. -/
theorem baseEquiv_mem_weightZeroMaps (h : Compatible 𝒰 𝓦.gr)
    {F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid} (hF : HasWeight 𝓦.gr 𝒰 𝒰' 0 F.F) :
    LInfHom.baseEquiv hs hs' (bijective_algebraMap_form_zero k) F ∈
      (weightZeroMaps 𝒰 𝒰' hs hs' h).obj (op ⦋0⦌) :=
  (hasWeight_tensor_iff h (LInfHom.isLin_F _)).2 fun D c hc ↦ by
    rw [LInfHom.baseEquiv_incS]
    exact tmk_mem_tensorWeight 1 (hF D c hc)

variable (hs hs') in
/-- **Homotopies.** Two `L∞`-morphisms `F₀` and `F₁` from `s` to `s'` are homotopic if their
vertices are joined by an edge in the space of all `L∞`-morphisms: there is an `L∞`-morphism between
the scalar extensions to the polynomial forms on the interval whose restrictions to the two
endpoints are `F₀` and `F₁`. -/
def Homotopic (F₀ F₁ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) : Prop :=
  Nonempty (SSet.Edge (X := mapSSet hs hs')
    (LInfHom.baseEquiv hs hs' (bijective_algebraMap_form_zero k) F₀)
    (LInfHom.baseEquiv hs hs' (bijective_algebraMap_form_zero k) F₁))

/-- Two `L∞`-morphisms that are homotopic with weight zero are homotopic. -/
theorem WeightZeroHomotopic.homotopic {F₀ F₁ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid}
    (H : WeightZeroHomotopic 𝒰 𝒰' hs hs' F₀ F₁) : Homotopic hs hs' F₀ F₁ :=
  let ⟨H, _, src, tgt⟩ := H
  ⟨.mk H (map_eq_baseEquiv_iff.2 src) (map_eq_baseEquiv_iff.2 tgt)⟩

/-- **Homotopies of weight zero are edges.** Two `L∞`-morphisms of weight zero are homotopic with
weight zero if and only if their vertices are joined by an edge in the space of morphisms of weight
zero. -/
theorem weightZeroHomotopic_iff_nonempty_edge (h : Compatible 𝒰 𝓦.gr)
    {F₀ F₁ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid}
    (h₀ : HasWeight 𝓦.gr 𝒰 𝒰' 0 F₀.F) (h₁ : HasWeight 𝓦.gr 𝒰 𝒰' 0 F₁.F) :
    WeightZeroHomotopic 𝒰 𝒰' hs hs' F₀ F₁ ↔
      Nonempty (SSet.Edge (X := weightZeroMaps 𝒰 𝒰' hs hs' h)
        ⟨_, baseEquiv_mem_weightZeroMaps h h₀⟩ ⟨_, baseEquiv_mem_weightZeroMaps h h₁⟩) := by
  refine ⟨fun ⟨H, hH, src, tgt⟩ ↦ ⟨.mk ⟨H, hH⟩ (Subtype.ext (map_eq_baseEquiv_iff.2 src))
    (Subtype.ext (map_eq_baseEquiv_iff.2 tgt))⟩, fun ⟨e⟩ ↦ ⟨e.edge.1, e.edge.2, ?_, ?_⟩⟩
  · exact map_eq_baseEquiv_iff.1 (congrArg Subtype.val e.src_eq)
  · exact map_eq_baseEquiv_iff.1 (congrArg Subtype.val e.tgt_eq)

end Space

/-! ### Contractibility -/

/-- The map from the boundary of the interval that sends the two vertices to `x₀` and to `x₁`. -/
private def boundaryOneDesc {X : SSet.{u}} (x₀ x₁ : X _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ X where
  app a := ↾fun s ↦ X.map (SimplexCategory.const a.unop ⦋0⦌ 0).op
    (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then x₀ else x₁)
  naturality a b f := by
    ext s
    -- a monotone map to `{0, 1}` that is not surjective is constant
    have key : SSet.stdSimplex.asOrderHom s.1 (f.unop.toOrderHom 0) =
        SSet.stdSimplex.asOrderHom s.1 0 := by
      by_contra h
      refine s.2 fun i ↦ ?_
      have : ∀ i x y : Fin 2, x ≠ y → i = x ∨ i = y := by decide
      rcases this i _ _ h with rfl | rfl
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    change X.map _ (if SSet.stdSimplex.asOrderHom s.1 (f.unop.toOrderHom 0) = 0 then x₀ else x₁) =
      X.map f (X.map _ _)
    rw [key]
    change _ = (X.map _ ≫ X.map f) _
    rw [← X.map_comp]
    rfl

/-- In a contractible Kan complex any two vertices are joined by an edge. -/
theorem nonempty_edge_of_isContractibleKan {X : SSet.{u}} (hX : IsContractibleKan X)
    (x₀ x₁ : X _⦋0⦌) : Nonempty (SSet.Edge x₀ x₁) := by
  obtain ⟨σ, hσ⟩ := hX 1 (boundaryOneDesc x₀ x₁)
  have key (i : Fin 2) : X.δ i (SSet.yonedaEquiv σ) =
      if (i.succAbove 0 : Fin 2) = 0 then x₀ else x₁ := by
    have h : SSet.stdSimplex.δ i ≫ σ = SSet.boundary.ι i ≫ boundaryOneDesc x₀ x₁ := by
      rw [← hσ, SSet.boundary.ι_ι_assoc]
    refine (SSet.stdSimplex.yonedaEquiv_δ_comp σ i).symm.trans ((congrArg _ h).trans ?_)
    change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (if (i.succAbove 0 : Fin 2) = 0 then x₀ else x₁) = _
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
      Limits.IsTerminal.hom_ext SimplexCategory.isTerminalZero _ _, op_id, X.map_id]
    rfl
  exact ⟨.mk (SSet.yonedaEquiv σ) (key 1) (key 0)⟩

section Contractible

variable {k A W W' M : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝒜 : ℤ → Submodule k A} {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰]
  {𝒰' : ℤ → Submodule k W'} [Decomposition 𝒰']
  {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
  {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
  {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
  {ℓ : LInfAlgebroid 𝓜.toGrModule} {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}
  (hw : IsWeightedOver 𝒜 𝒰 𝒰' s s' p p')

omit [CharZero k] in
include hs hs' hw in
/-- **Existence of morphisms of weight zero.** Let `𝓐` have no nonzero elements of negative degree.
Let `p` and `p'` be strict morphisms from `s` and `s'` to an `L∞`-algebroid `ℓ`. Let `p'` be
surjective with a kernel that is acyclic for a finite filtration, and let `s` be graded projective
with generators in degrees that are bounded above. Let the two structures have compatible weights
over `ℓ`. Then there is an `L∞`-morphism from `s` to `s'` all of whose Taylor coefficients have
weight zero; its composition with `p'` is `p`. -/
theorem IsWeightedOver.exists_hom [Algebra ℚ k] (h𝓐 : 𝓐.IsNonneg) (𝓔 : DualBasis 𝓦.toGrModule)
    (h𝓔 : 𝓔.BoundedAbove) (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p')
    (hp'' : Function.Surjective p') {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p' 𝓝) :
    ∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      (∀ c, p' (F.F c) = p (letter 𝓦.gr c)) ∧ HasWeight 𝓦.gr 𝒰 𝒰' 0 F.F := by
  have hwP : IsWeightedLift 𝒜 𝒰 𝒰' s s' p' hp.toLInfHom.F :=
    { span := hw.span
      source := hw.source
      target := hw.target
      source_q := hw.source_q
      target_q := hw.target_q
      ker := hw.ker
      lift := fun D c hc ↦ hw.lift D _ (letter_mem_of_mem_wordWeight hc) }
  exact hwP.exists_lift h𝓐 𝓔 h𝓔 hs hs' hp' hp'' h𝓝

section Filling

variable (h𝓐 : 𝓐.IsNonneg) (𝓔 : DualBasis 𝓦.toGrModule) (h𝓔 : 𝓔.BoundedAbove)
  (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓜.gr x) = 0) → x = 0)
  (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
  (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p')
  (hp'' : Function.Surjective p') {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p' 𝓝)

include hw h𝓐 h𝓔 hℓ hinj hp hp' hp'' h𝓝

/-- Morphisms of weight zero over the faces of a simplex that agree on the common faces come from a
morphism of weight zero over the simplex. -/
private theorem IsWeightedOver.exists_filling (n : ℕ)
    (t : Fin (n + 2) → LInfHom (s.tensor (formCdga k n) hs).toPreLInfAlgebroid
      (s'.tensor (formCdga k n) hs').toPreLInfAlgebroid)
    (hw' : ∀ i, HasWeight (𝓦.tensor (formCdga k n)).gr (tensorWeight (formCdga k n) 𝓦.toGrModule 𝒰)
      (tensorWeight (formCdga k n) 𝓦'.toGrModule 𝒰') 0 (t i).F)
    (ht : ∀ i j, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j →
        (t i).map (formPullback k f) = (t j).map (formPullback k g)) :
    ∃ F : LInfHom (s.tensor (formCdga k (n + 1)) hs).toPreLInfAlgebroid
        (s'.tensor (formCdga k (n + 1)) hs').toPreLInfAlgebroid,
      HasWeight (𝓦.tensor (formCdga k (n + 1))).gr
        (tensorWeight (formCdga k (n + 1)) 𝓦.toGrModule 𝒰)
        (tensorWeight (formCdga k (n + 1)) 𝓦'.toGrModule 𝒰') 0 F.F ∧
      ∀ i, F.map (formPullback k (SimplexCategory.δ i)) = t i := by
  have hb := formCdga_bounded k (isUnit_iff_ne_zero.2 two_ne_zero)
  -- every morphism between the scalar extensions is a morphism over `ℓ`
  let G (i : Fin (n + 2)) : HomOver (formCdga k n) s hs s' hs' 𝓜 p p' :=
    ⟨t i, LInfHom.lmap_eq_of_injective_anchor hℓ hinj hp hp' (t i)⟩
  obtain ⟨F, hFw, hF⟩ := hw.exists_lift (hs := hs) (hs' := hs') (𝓑' := fun _ ↦ formCdga k n) h𝓐
    (formCdga_isNonneg k (n + 1)) (hb (n + 1)) 𝓔 h𝓔 hℓ hp hp' hp'' h𝓝
    (fun i ↦ formPullback k (SimplexCategory.δ i)) G hw' fun z ↦
      exists_form_extension 𝓦'.toGrModule _ fun i j a f g hfg ↦ by
        have key (i) (f : a ⟶ ⦋n⦌) := LInfHom.map_spec (formPullback k f) (t i)
          (bmapS 𝓦.toGrModule (formPullback k (SimplexCategory.δ i)) z)
        have hc (i) (f : a ⟶ ⦋n⦌) := ParamExt.bmapS_comp 𝓦.toGrModule (formPullback k f)
          (formPullback k (SimplexCategory.δ i)) z
        refine (key i f).symm.trans (Eq.trans ?_ (key j g))
        rw [ht i j a f g hfg, ← hc, ← hc, ← formPullback_comp, ← formPullback_comp, hfg]
  exact ⟨F.F, hFw, fun i ↦ LInfHom.map_eq (hF i)⟩

/-- **Contractibility of the space of morphisms of weight zero.** Let `𝓐` have no nonzero elements
of negative degree. Let `p` and `p'` be strict morphisms from `s` and `s'` to an `L∞`-algebroid `ℓ`
in which an element with zero anchor is zero. Let `p'` be surjective with a kernel that is acyclic
for a finite filtration, and let `s` be graded projective with generators in degrees that are
bounded above. Let the two structures have compatible weights over `ℓ`. Then the space of all
`L∞`-morphisms of weight zero from `s` to `s'` is a contractible Kan complex. -/
theorem IsWeightedOver.isContractibleKan_weightZeroMaps :
    IsContractibleKan (weightZeroMaps 𝒰 𝒰' hs hs' hw.source.compatible.symm : SSet.{u}) := by
  refine isContractibleKan_of_faces ?_ fun n t ht ↦ ?_
  · obtain ⟨F, -, hF⟩ := hw.exists_hom hs hs' h𝓐 𝓔 h𝓔 hp hp' hp'' h𝓝
    exact ⟨⟨_, baseEquiv_mem_weightZeroMaps hw.source.compatible.symm hF⟩⟩
  · obtain ⟨F, hFw, hF⟩ := hw.exists_filling hs hs' h𝓐 𝓔 h𝓔 hℓ hinj hp hp' hp'' h𝓝 n
      (fun i ↦ (t i).1) (fun i ↦ (t i).2)
      fun i j a f g hfg ↦ congrArg Subtype.val (ht i j a f g hfg)
    exact ⟨⟨F, hFw⟩, fun i ↦ Subtype.ext (hF i)⟩

/-- **Uniqueness of morphisms of weight zero.** Under the hypotheses of
`IsWeightedOver.isContractibleKan_weightZeroMaps` any two `L∞`-morphisms of weight zero from `s` to
`s'` are homotopic with weight zero. -/
theorem IsWeightedOver.weightZeroHomotopic
    {F₀ F₁ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid}
    (h₀ : HasWeight 𝓦.gr 𝒰 𝒰' 0 F₀.F) (h₁ : HasWeight 𝓦.gr 𝒰 𝒰' 0 F₁.F) :
    WeightZeroHomotopic 𝒰 𝒰' hs hs' F₀ F₁ :=
  (weightZeroHomotopic_iff_nonempty_edge hw.source.compatible.symm h₀ h₁).2 <|
    nonempty_edge_of_isContractibleKan (hw.isContractibleKan_weightZeroMaps hs hs' h𝓐 𝓔 h𝓔 hℓ hinj
      hp hp' hp'' h𝓝) _ _

end Filling

end Contractible

end Resolution
