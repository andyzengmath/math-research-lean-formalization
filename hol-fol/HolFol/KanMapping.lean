module

public import HolFol.HomotopyInverse
public import HolFol.HornForms
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.FundamentalGroupoid

/-!
# The mapping spaces of `L∞`-algebroids are Kan complexes

Let `k` be a field of characteristic zero and `A` a commutative `k`-algebra. The `n`-simplices of
the mapping space `Map X Y` of two `L∞`-algebroids over `A` are the `L∞`-morphisms over the algebra
`Ω (Δ ^ n)` of the polynomial forms on the simplex (`HolFol.mapSSet`).

* `HolFol.LInfAlgebroidCat.kanComplex_mapSSet`: if the module of `X` is projective over `A`, if the
  degrees of `X` are bounded above, and if `Y` has no higher anchors, then `Map X Y` is a Kan
  complex. There is no condition on the degrees and on the module of `Y`.
* `HolFol.kanComplex_sHom`: the full simplicial subcategory of the connective `L∞`-algebroids over
  `A` with projective modules (`HolFol.ProjectiveAlgebroid`) is locally Kan, that is, all its
  mapping spaces are Kan complexes. This is the first statement of the proposition on the connective
  polynomial presentation in the paper on global `L∞`-algebroid resolutions. For connective `X` the
  mapping space is isomorphic to the polynomial mapping space of the paper by
  `HolFol.LInfAlgebroidCat.exists_iso_mapPoly`. The same holds for the full simplicial subcategory
  of the geometric `L∞`-algebroids (`HolFol.GeometricAlgebroid`), whose modules are in addition
  finitely generated in every degree.
* `HolFol.LInfAlgebroidCat.homotopic_iff_nonempty_edge`: for `X` and `Y` as in the first theorem,
  two `L∞`-morphisms are homotopic if and only if they are joined by one homotopy, that is, by one
  edge of the mapping space.
* So the homotopies in the theorems on homotopy inverses can be taken to be single edges:
  `HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse_edge`,
  `HolFol.LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv_edge` and
  `HolFol.LInfAlgebroidCat.IsResolution.exists_homotopyEquiv_edge`.

The first theorem is proved as follows. Simplices on the faces of a horn `Λ` are `L∞`-morphisms over
the forms on the faces. If they agree on the common faces, then they come from one `L∞`-morphism
over the algebra `Ω (Λ)` of the forms on the horn (`HolFol.LInfHom.exists_of_horn`). This is a
morphism `P : X → Y ⊠ Ω (Λ)` over `A`, where `Y ⊠ 𝓑` consists of the elements of `𝓑 ⊗ Y` with
constant anchor. The restriction `Y ⊠ Ω (Δ ^ n) → Y ⊠ Ω (Λ)` is a strict morphism. It is surjective
(`HolFol.LInfAlgebroidCat.cotensorLin_hornRestrict_surjective`), and its kernel is acyclic
(`HolFol.LInfAlgebroidCat.exists_isAcyclicKernel_cotensorLin_hornRestrict`), because the contraction
of the simplex to the vertex of the horn preserves the forms which vanish on the horn. So `P` lifts
to `Y ⊠ Ω (Δ ^ n)`, and the lift is the required simplex.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial Opposite SimplicialCategory

/-! ### A criterion for Kan complexes -/

/-- A simplicial set is a Kan complex as soon as every family of simplices on the faces of a horn
which agree on the common faces comes from a simplex. -/
theorem kanComplex_of_faces {X : SSet.{u}}
    (h : ∀ (n : ℕ) (i : Fin (n + 2)) (t : {j : Fin (n + 2) // j ≠ i} → X _⦋n⦌),
      (∀ j l, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
        f ≫ SimplexCategory.δ j.1 = g ≫ SimplexCategory.δ l.1 →
          X.map f.op (t j) = X.map g.op (t l)) →
      ∃ s : X _⦋n + 1⦌, ∀ j, X.map (SimplexCategory.δ j.1).op s = t j) : SSet.KanComplex X := by
  refine SSet.KanComplex.iff.2 fun n i t ht ↦ ?_
  obtain ⟨β, hβ⟩ := ht.exists_desc
  obtain ⟨s, hs⟩ := h n i (fun j ↦ SSet.yonedaEquiv (t j.1 j.2)) fun j l a f g hfg ↦ by
    have key : SSet.stdSimplex.map f ≫ SSet.horn.ι i j.1 j.2 =
        SSet.stdSimplex.map g ≫ SSet.horn.ι i l.1 l.2 := by
      rw [← cancel_mono Λ[n + 1, i].ι, Category.assoc, Category.assoc, SSet.horn.ι_ι,
        SSet.horn.ι_ι]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        ((congrArg SSet.stdSimplex.map hfg).trans (SSet.stdSimplex.map_comp _ _))
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← hβ j.1 j.2, ← hβ l.1 l.2,
      ← Category.assoc, ← Category.assoc, key]
  refine ⟨SSet.yonedaEquiv.symm s, fun j hj ↦ ?_⟩
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_eq]
  exact hs ⟨j, hj⟩

/-! ### Gluing of morphisms over algebras of parameters -/

/-- Jointly injective linear maps over a field stay jointly injective after the tensor product with
a vector space. -/
theorem eq_zero_of_rTensor {k B V : Type*} [Field k] [AddCommGroup B] [Module k B]
    [AddCommGroup V] [Module k V] {I : Type*} {B' : I → Type*} [∀ i, AddCommGroup (B' i)]
    [∀ i, Module k (B' i)] {f : ∀ i, B →ₗ[k] B' i} (hf : ∀ b, (∀ i, f i b = 0) → b = 0)
    {x : B ⊗[k] V} (hx : ∀ i, (f i).rTensor V x = 0) : x = 0 := by
  classical
  let β := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight β).map_eq_zero_iff.1 (Finsupp.ext fun n ↦ ?_)
  refine (TensorProduct.equivFinsuppOfBasisRight_apply β x n).trans (hf _ fun i ↦ ?_)
  refine (LinearMap.congr_fun (f := f i ∘ₗ (TensorProduct.rid k B).toLinearMap ∘ₗ
    LinearMap.lTensor B (β.coord n)) (g := (TensorProduct.rid k (B' i)).toLinearMap ∘ₗ
      LinearMap.lTensor (B' i) (β.coord n) ∘ₗ (f i).rTensor V)
    (TensorProduct.ext' fun b v ↦ ?_) x).trans ?_
  · simp
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero, map_zero]

section Glue

variable {k A B : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {I : Type*} {B' : I → Type*} [∀ i, Ring (B' i)] [∀ i, Algebra k (B' i)]
  {𝓑' : ∀ i, Cdga k (B' i)}
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}

/-- **Gluing of morphisms.** Let `φ i : 𝓑 → 𝓑' i` be jointly injective homomorphisms of algebras of
parameters, and let `L∞`-morphisms `t i` over `𝓑' i` be given such that for every tuple in `𝓦` there
is one element of `𝓑 ⊗ 𝓦'` whose image is, for all `i`, the value of `t i` on the tuple. Then there
is an `L∞`-morphism over `𝓑` which induces all `t i`. -/
theorem LInfHom.exists_glue {φ : ∀ i, CdgaHom 𝓑 (𝓑' i)}
    (hφ : ∀ b, (∀ i, (φ i).toAlgHom b = 0) → b = 0)
    (t : ∀ i, LInfHom (s.tensor (𝓑' i) hs).toPreLInfAlgebroid
      (s'.tensor (𝓑' i) hs').toPreLInfAlgebroid)
    (ht : ∀ c, ∃ y : TMod 𝓑 𝓦'.toGrModule, ∀ i,
      bmap 𝓦'.toGrModule (φ i) y = (t i).F (incS (𝓑' i) 𝓦.toGrModule c)) :
    ∃ F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid,
      ∀ i, F.map (φ i) = t i := by
  have inj (x : TMod 𝓑 𝓦'.toGrModule) (hx : ∀ i, bmap 𝓦'.toGrModule (φ i) x = 0) : x = 0 :=
    eq_zero_of_rTensor (f := fun i ↦ (φ i).toAlgHom.toLinearMap) hφ hx
  have inj' {x y : TMod 𝓑 𝓦'.toGrModule}
      (h : ∀ i, bmap 𝓦'.toGrModule (φ i) x = bmap 𝓦'.toGrModule (φ i) y) : x = y :=
    sub_eq_zero.1 (inj _ fun i ↦ by rw [map_sub, h, sub_self])
  have injA {a a' : TAlg 𝓑 𝓐} (h : ∀ i, ((φ i).tensor 𝓐).toAlgHom a =
      ((φ i).tensor 𝓐).toAlgHom a') : a = a' := by
    refine (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.injective (sub_eq_zero.1
      (eq_zero_of_rTensor (f := fun i ↦ (φ i).toAlgHom.toLinearMap) hφ fun i ↦ ?_))
    rw [map_sub, sub_eq_zero]
    have e : (φ i).toAlgHom.toLinearMap.rTensor A ∘ₗ
        (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.toLinearMap =
        (GradedTensorProduct.of k (𝓑' i).gr 𝓐.gr).symm.toLinearMap ∘ₗ
          ((φ i).tensor 𝓐).toAlgHom.toLinearMap :=
      tm_ext fun _ _ b _ a _ ↦ (congrArg (GradedTensorProduct.of k (𝓑' i).gr 𝓐.gr).symm
        ((φ i).tensor_tm b a)).symm
    exact (LinearMap.congr_fun e a).trans ((congrArg
      (GradedTensorProduct.of k (𝓑' i).gr 𝓐.gr).symm (h i)).trans (LinearMap.congr_fun e a').symm)
  obtain ⟨f, -, hf⟩ := exists_hom_of_projections (pr₀ := (0 : TMod 𝓑 𝓦'.toGrModule →ₗ[k] W'))
    (pr := fun i ↦ bmap 𝓦'.toGrModule (φ i)) (fun x _ h ↦ inj x h) (g₀ := 0)
    (g := fun i ↦ (t i).F ∘ₗ (incS (𝓑' i) 𝓦.toGrModule).toLinearMap)
    (fun c ↦ (ht c).imp fun y hy ↦ ⟨rfl, hy⟩)
  have hf' (i c) : bmap 𝓦'.toGrModule (φ i) (f c) = (t i).F (incS (𝓑' i) 𝓦.toGrModule c) := hf i c
  have f_one : f 1 = 0 := inj _ fun i ↦ by rw [hf', map_one, (t i).F_one]
  have hfh : IsHomog (GSym.gr 𝓦.gr) (𝓦'.toGrModule.tensor 𝓑).gr 0 f := fun j c hc ↦
    mem_gr_of_projections (𝒳 := (𝓦'.toGrModule.tensor 𝓑).gr) (𝒴 := 𝓦'.gr)
      (pr₀ := 0) (𝒩 := fun i ↦ (𝓦'.toGrModule.tensor (𝓑' i)).gr)
      (fun _ _ _ ↦ zero_mem _) (fun i ↦ bmap_mem (φ i)) (fun x _ h ↦ inj x h) (zero_mem _)
      fun i ↦ by
        rw [hf']
        exact (t i).isHomog_F _ _ (map_mem_wt _ _ _ hc)
  have h0 : ∀ i : ℤ, (0 * i).negOnePow = 1 := fun i ↦ by rw [zero_mul, Int.negOnePow_zero]
  have e₁ (i a) : ((φ i).tensor 𝓐).toAlgHom (tm 𝓑 𝓐 1 a) = tm (𝓑' i) 𝓐 1 a := by
    rw [CdgaHom.tensor_tm, map_one (φ i).toAlgHom]
  have hexp (i c) : bmapS 𝓦'.toGrModule (φ i) (expo (ℳ := (𝓦'.toGrModule.tensor 𝓑).gr) f c) =
      expo (ℳ := (𝓦'.toGrModule.tensor (𝓑' i)).gr) (t i).F (incS (𝓑' i) 𝓦.toGrModule c) := by
    refine (map_expo hfh f_one (bmap 𝓦'.toGrModule (φ i)) (bmap_mem (φ i)) c).trans ?_
    rw [show bmap 𝓦'.toGrModule (φ i) ∘ₗ f =
      (t i).F ∘ₗ (incS (𝓑' i) 𝓦.toGrModule).toLinearMap from LinearMap.ext (hf' i)]
    exact (expo_map _ _ c).symm
  obtain ⟨F, hF⟩ := LInfHom.exists_of_incS (𝓑 := 𝓑) (s := s) (s' := s') (hs := hs) (hs' := hs')
    f_one hfh
    (fun j a ha x c ↦ inj' fun i ↦ by
      rw [bmap_smul, e₁, hf', hf', ParamExt.incS_ι_mul, ParamExt.incS_ι_mul,
        ← ParamExt.one_tm_smul_one_tmk, (t i).isLin_F (ParamExt.one_tm_mem ha), h0, one_smul])
    (fun c ↦ inj' fun i ↦ by
      rw [hf']
      refine ((s'.tensor_bmap (φ i) hs').1 _).symm.trans ((congrArg _ (hexp i c)).trans
        (((t i).map_q _).trans ?_))
      exact congrArg (t i).F
        (map_coder _ _ (fun c ↦ ((s.tensor_spec (𝓑' i) hs).2.1 c).symm) c).symm)
    (fun a c ↦ injA fun i ↦ by
      rw [e₁]
      refine ((s'.tensor_bmap (φ i) hs').2 _ _).symm.trans ?_
      rw [e₁, hexp, ← (t i).map_Q]
      exact (s.tensor_spec (𝓑' i) hs).2.2.1 a c)
  refine ⟨F, fun i ↦ LInfHom.ext_incS fun c ↦ ?_⟩
  rw [← hf', ← hF, ← LInfHom.map_spec, bmapS_incS]

end Glue

section Horn

variable {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}

/-- **Morphisms over the forms on a horn.** Let `L∞`-morphisms over the forms on the faces of a horn
be given, which agree on the common faces. Then there is one `L∞`-morphism over the algebra of the
forms on the horn which induces all of them. -/
theorem LInfHom.exists_of_horn {n : ℕ} (i : Fin (n + 2))
    (t : {j : Fin (n + 2) // j ≠ i} → LInfHom (s.tensor (formCdga k n) hs).toPreLInfAlgebroid
      (s'.tensor (formCdga k n) hs').toPreLInfAlgebroid)
    (ht : ∀ j l, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ j.1 = g ≫ SimplexCategory.δ l.1 →
        (t j).map (formPullback k f) = (t l).map (formPullback k g)) :
    ∃ F : LInfHom (s.tensor (hornCdga k n i) hs).toPreLInfAlgebroid
      (s'.tensor (hornCdga k n i) hs').toPreLInfAlgebroid, ∀ j, F.map (hornFace k n i j) = t j := by
  refine LInfHom.exists_glue
    (fun b hb ↦ hornForms_ext fun j ↦ (hb j).trans (map_zero (hornFace k n i j).toAlgHom).symm) t
    fun c ↦ ?_
  obtain ⟨y, hy⟩ := exists_form_extension_horn 𝓦'.toGrModule i
    (fun j ↦ (t j).F (incS (formCdga k n) 𝓦.toGrModule c)) fun j l a f g hfg ↦ by
      have key (j) (f : a ⟶ ⦋n⦌) := (t j).map_spec (formPullback k f) (incS _ 𝓦.toGrModule c)
      rw [← key, ← key, bmapS_incS, bmapS_incS, ht j l a f g hfg]
  exact ⟨bmap 𝓦'.toGrModule (hornRestrict k n i) y, fun j ↦ by
    rw [← bmap_comp, hornFace_comp_hornRestrict, hy]⟩

end Horn

namespace LInfAlgebroidCat

/-! ### Change of the parameters of families with constant anchor -/

section Parameters

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {B B' : Type u} [Ring B] [Algebra k B] [Nontrivial B] [Ring B'] [Algebra k B']
  [Nontrivial B'] {𝓑 : Cdga k B} {𝓑' : Cdga k B'}
variable (Y : LInfAlgebroidCat (Cdga.ofComm k A)) (h : Y.str.StrictAnchor)

/-- The linear map `Y ⊠ 𝓑 → Y ⊠ 𝓑'` which is induced by a homomorphism `φ : 𝓑 → 𝓑'` of the algebras
of parameters. -/
noncomputable def cotensorLin (φ : CdgaHom 𝓑 𝓑') :
    (Y.cotensor h 𝓑).carrier →ₗ[A] (Y.cotensor h 𝓑').carrier :=
  cotensorMap Y.dg (DGModule.ofDerivations ⊤)
    (Y.str.anchor.codRestrict ⊤ fun _ ↦ Submodule.mem_top) φ

/-- The elements of `Y ⊠ 𝓑` are elements of `𝓑 ⊗ Y`, and the change of parameters is `φ ⊗ 1` on
these elements. -/
theorem cotensorIncl_cotensorLin (φ : CdgaHom 𝓑 𝓑') (z : (Y.cotensor h 𝓑).carrier) :
    Y.cotensorIncl h 𝓑' (Y.cotensorLin h φ z) =
      bmap Y.dg.toGrModule φ (Y.cotensorIncl h 𝓑 z) := rfl

/-- The change of parameters is a strict morphism. -/
theorem isStrictHom_cotensorLin (φ : CdgaHom 𝓑 𝓑') :
    IsStrictHom (Y.cotensor h 𝓑).str.toPreLInfAlgebroid (Y.cotensor h 𝓑').str.toPreLInfAlgebroid
      (Y.cotensorLin h φ) :=
  LInfAlgebroid.isStrictHom_cotensorMap Y.str_ι
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top)
    (h.isStrictHom_anchor _ _) φ

omit [CommRing A] [Algebra k A] [Nontrivial B] in
/-- A linear map over a field has a generalized inverse. -/
private theorem exists_generalizedInverse {V D : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup D] [Module k D] (ρ : V →ₗ[k] D) : ∃ σ : D →ₗ[k] V, ∀ y, ρ (σ (ρ y)) = ρ y := by
  obtain ⟨σ₀, hσ₀⟩ := ρ.rangeRestrict.exists_rightInverse_of_surjective ρ.range_rangeRestrict
  obtain ⟨σ, hσ⟩ := LinearMap.exists_extend σ₀
  refine ⟨σ, fun y ↦ ?_⟩
  have e : σ (ρ y) = σ₀ (ρ.rangeRestrict y) := LinearMap.congr_fun hσ (ρ.rangeRestrict y)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hσ₀ (ρ.rangeRestrict y))

/-- The anchor of an element `z` of `Y ⊠ 𝓑` is the anchor of the value of `z` at a point. -/
theorem anchor_cotensorEval (ε : 𝓑.Point) (z : (Y.cotensor h 𝓑).carrier) :
    Y.str.anchor (Y.cotensorEval h ε z) = (Y.cotensor h 𝓑).str.anchor z :=
  Derivation.ext fun a ↦ (congrArg (Y.str.Q a) (GSym.map_ι _
    (Y.isStrictHom_cotensorEval h ε).map_mem z)).symm.trans
      ((Y.isStrictHom_cotensorEval h ε).map_Q a (ι _ z)).symm

/-- **The change of parameters is surjective.** Let `φ : 𝓑 → 𝓑'` be surjective, and let `𝓑'` have a
point. Then every element of `Y ⊠ 𝓑'` lifts to `Y ⊠ 𝓑`. -/
theorem cotensorLin_surjective {φ : CdgaHom 𝓑 𝓑'} (hφ : Function.Surjective φ.toAlgHom)
    (ε : 𝓑'.Point) : Function.Surjective (Y.cotensorLin h φ) := fun z ↦ by
  let ρ : Y.carrier →ₗ[k] Derivation k A A := Y.str.anchor.restrictScalars k
  obtain ⟨σ, hσ⟩ := exists_generalizedInverse ρ
  let π : Y.carrier →ₗ[k] Y.carrier := .id - σ ∘ₗ ρ
  let y := Y.cotensorEval h ε z
  have hy : ρ y = (Y.cotensor h 𝓑').str.anchor z := Y.anchor_cotensorEval h ε z
  -- a lift of `z - 1 ⊗ y` to `𝓑 ⊗ Y`, and its projection to the elements with zero anchor
  obtain ⟨w, hw⟩ : ∃ w : TMod 𝓑 Y.dg.toGrModule, bmap Y.dg.toGrModule φ w =
      Y.cotensorIncl h 𝓑' z - tmk 𝓑' Y.dg.toGrModule 1 y :=
    LinearMap.rTensor_surjective Y.carrier (g := φ.toAlgHom.toLinearMap) hφ _
  have hπ (v : B ⊗[k] Y.carrier) : ρ.lTensor B (π.lTensor B v) = 0 := by
    rw [← LinearMap.lTensor_comp_apply, show ρ ∘ₗ π = 0 from LinearMap.ext fun x ↦ by
      simp [π, hσ], LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hπ' (v : B' ⊗[k] Y.carrier) (hv : ρ.lTensor B' v = 0) : π.lTensor B' v = v := by
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_comp_apply, hv, map_zero,
      sub_zero, LinearMap.lTensor_id_apply]
  have hz := Y.lTensor_anchor_cotensorIncl h 𝓑' z
  have hw' : ρ.lTensor B' (Y.cotensorIncl h 𝓑' z - tmk 𝓑' Y.dg.toGrModule 1 y :
      B' ⊗[k] Y.carrier) = 0 := by
    refine (map_sub _ _ _).trans (sub_eq_zero.2 (hz.trans ?_))
    exact ((LinearMap.lTensor_tmul B' ρ 1 y).trans (congrArg (1 ⊗ₜ[k] ·) hy)).symm
  let w' : TMod 𝓑 Y.dg.toGrModule := (π.lTensor B w : B ⊗[k] Y.carrier)
  obtain ⟨z', hz'⟩ := (Y.mem_range_cotensorIncl h 𝓑
    (z := w' + tmk 𝓑 Y.dg.toGrModule 1 y)).2 ⟨ρ y, by
      refine (map_add _ _ _).trans ((congrArg (· + _) (hπ w)).trans ((zero_add _).trans ?_))
      exact LinearMap.lTensor_tmul B ρ 1 y⟩
  refine ⟨z', Y.cotensorIncl_injective h 𝓑' ?_⟩
  rw [cotensorIncl_cotensorLin, hz', map_add, bmap_tmk, map_one φ.toAlgHom]
  have hc : bmap Y.dg.toGrModule φ w' =
      (π.lTensor B' (bmap Y.dg.toGrModule φ w : B' ⊗[k] Y.carrier) : B' ⊗[k] Y.carrier) :=
    LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ φ.toAlgHom.toLinearMap π).trans
      (LinearMap.lTensor_comp_rTensor _ φ.toAlgHom.toLinearMap π).symm) w
  rw [hc, hw, hπ' _ hw']
  exact sub_add_cancel _ _

/-- **The kernel of the change of parameters is acyclic.** Let `φ : 𝓑 → 𝓑'` be surjective, and let
`r` be an operator of degree `-1` on `𝓑` with `r 1 = 0` which preserves the kernel of `φ`, such that
`d r + r d` is the difference of the identity and of the value at a point of `𝓑'`. Then the kernel
of `Y ⊠ 𝓑 → Y ⊠ 𝓑'` is acyclic. -/
theorem exists_isAcyclicKernel_cotensorLin {φ : CdgaHom 𝓑 𝓑'}
    (hφ : Function.Surjective φ.toAlgHom) (ε : 𝓑'.Point) {r : B →ₗ[k] B}
    (hr : IsHomog 𝓑.gr 𝓑.gr (-1) r) (hr₁ : r 1 = 0)
    (hrφ : ∀ b, φ.toAlgHom b = 0 → φ.toAlgHom (r b) = 0)
    (hrd : ∀ b, 𝓑.d (r b) + r (𝓑.d b) = b - algebraMap k B (ε.toAlgHom (φ.toAlgHom b))) :
    ∃ 𝓝 : FilModule (Cdga.ofComm k A) (Y.cotensor h 𝓑).carrier,
      IsAcyclicKernel (Y.cotensor h 𝓑).dg (Y.cotensorLin h φ) 𝓝 := by
  -- the operator `r` induces an operator on `𝓑'`
  obtain ⟨σ, hσ⟩ := φ.toAlgHom.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hφ)
  let r' : B' →ₗ[k] B' := φ.toAlgHom.toLinearMap ∘ₗ r ∘ₗ σ
  have hr' (b : B) : φ.toAlgHom (r b) = r' (φ.toAlgHom b) := by
    have e : φ.toAlgHom (b - σ (φ.toAlgHom b)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hσ (φ.toAlgHom b)).symm
    have e' := hrφ _ e
    rwa [map_sub, map_sub, sub_eq_zero] at e'
  have hb (y : TMod 𝓑 Y.dg.toGrModule) : bmap Y.dg.toGrModule φ (hmap Y.dg.toGrModule r y) =
      hmap (𝓑' := 𝓑') Y.dg.toGrModule r' (bmap Y.dg.toGrModule φ y) :=
    LinearMap.congr_fun (f := bmap Y.dg.toGrModule φ ∘ₗ hmap (𝓑' := 𝓑) Y.dg.toGrModule r)
      (g := hmap (𝓑' := 𝓑') Y.dg.toGrModule r' ∘ₗ bmap Y.dg.toGrModule φ)
      (tmk_ext_all fun b x ↦ congrArg (tmk 𝓑' Y.dg.toGrModule · x) (hr' b)) y
  have hd₁ : 𝓑.d 1 = 0 := 𝓑.d_one
  -- the value at the point as a homomorphism to the constants
  let e : CdgaHom 𝓑 𝓑 :=
    { toAlgHom := (Algebra.ofId k B).comp (ε.comp φ).toAlgHom
      map_mem := fun {i b} hb ↦ by
        change algebraMap k B ((ε.comp φ).toAlgHom b) ∈ 𝓑.gr i
        obtain rfl | hi := eq_or_ne i 0
        · rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
        · rw [Cdga.Point.eq_zero (𝓑 := 𝓑) (ε.comp φ) hi hb, map_zero]
          exact zero_mem _
      map_d := fun b ↦ by
        change algebraMap k B ((ε.comp φ).toAlgHom (𝓑.d b)) =
          𝓑.d (algebraMap k B ((ε.comp φ).toAlgHom b))
        rw [Cdga.Point.apply_d (𝓑 := 𝓑) (ε.comp φ), map_zero, Algebra.algebraMap_eq_smul_one,
          map_smul, hd₁, smul_zero] }
  have he (y : TMod 𝓑 Y.dg.toGrModule) (hy : bmap Y.dg.toGrModule φ y = 0) :
      bmap Y.dg.toGrModule e y = 0 :=
    (LinearMap.congr_fun (f := bmap Y.dg.toGrModule e)
      (g := hmap (𝓑 := 𝓑') (𝓑' := 𝓑) Y.dg.toGrModule
        ((Algebra.ofId k B).comp ε.toAlgHom).toLinearMap ∘ₗ bmap Y.dg.toGrModule φ)
      (tmk_ext_all fun b x ↦ rfl) y).trans ((congrArg _ hy).trans (map_zero _))
  refine exists_isAcyclicKernel_of_map_d (Y.cotensor h 𝓑).dg (fun z hz ↦ ?_)
    fun m z hz hz₀ hd ↦ ?_
  · rw [(Y.isStrictHom_cotensorLin h φ).map_d (Y.cotensor h 𝓑).str_ι (Y.cotensor h 𝓑').str_ι, hz,
      map_zero]
  · -- the anchor of `r z` is zero, since the anchor of `z` is constant and `r 1 = 0`
    obtain ⟨w, hw⟩ : ∃ w, Y.cotensorIncl h 𝓑 w =
        hmap (𝓑 := 𝓑) (𝓑' := 𝓑) Y.dg.toGrModule r (Y.cotensorIncl h 𝓑 z) := by
      refine (Y.mem_range_cotensorIncl h 𝓑).2 ⟨0, ?_⟩
      refine (LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
        (LinearMap.rTensor_comp_lTensor _ _ _).symm)
          (Y.cotensorIncl h 𝓑 z : B ⊗[k] Y.carrier)).trans ?_
      refine (congrArg (r.rTensor _) (Y.lTensor_anchor_cotensorIncl h 𝓑 z)).trans ?_
      rw [LinearMap.rTensor_tmul, hr₁, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    have hz' : bmap Y.dg.toGrModule φ (Y.cotensorIncl h 𝓑 z) = 0 := by
      rw [← cotensorIncl_cotensorLin, hz₀, map_zero]
    refine ⟨w, ?_, Y.cotensorIncl_injective h 𝓑' ?_, Y.cotensorIncl_injective h 𝓑 ?_⟩
    · change Y.cotensorIncl h 𝓑 w ∈ (Y.dg.tensor 𝓑).gr (m - 1)
      rw [hw]
      exact isHomog_hmap Y.dg.toGrModule hr m _ hz
    · rw [cotensorIncl_cotensorLin, hw, hb, hz', map_zero, map_zero]
    · have hd' : (Y.dg.tensor 𝓑).d (Y.cotensorIncl h 𝓑 z) = 0 := by
        rw [← cotensorIncl_d, hd, map_zero]
      have := hmap_d_add (φ := .id 𝓑) (ψ := e) Y.dg hr (fun b ↦ hrd b) (Y.cotensorIncl h 𝓑 z)
      rw [hd', map_zero, add_zero, bmap_id, he _ hz', sub_zero] at this
      rw [cotensorIncl_d, hw, this]

end Parameters

/-! ### The mapping spaces are Kan complexes -/

section Kan

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **Lifting of the parameters.** Let `X` have a projective module and degrees which are bounded
above, and let `Y` have no higher anchors. Let `φ : 𝓑 → 𝓑'` be a surjective homomorphism of algebras
of parameters, and suppose that `𝓑` has a contraction to a point of `𝓑'` which preserves the kernel
of `φ`. Then every `L∞`-morphism over `𝓑'` lifts to an `L∞`-morphism over `𝓑`. -/
theorem exists_map_eq [Module.Projective A X.carrier] {b : ℤ} (hX : ∀ i, b < i → X.dg.gr i = ⊥)
    (h : Y.str.StrictAnchor) {B B' : Type u} [Ring B] [Algebra k B] [Nontrivial B] [Ring B']
    [Algebra k B'] [Nontrivial B'] {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {φ : CdgaHom 𝓑 𝓑'}
    (hφ : Function.Surjective φ.toAlgHom) (ε : 𝓑'.Point) {r : B →ₗ[k] B}
    (hr : IsHomog 𝓑.gr 𝓑.gr (-1) r) (hr₁ : r 1 = 0)
    (hrφ : ∀ b, φ.toAlgHom b = 0 → φ.toAlgHom (r b) = 0)
    (hrd : ∀ b, 𝓑.d (r b) + r (𝓑.d b) = b - algebraMap k B (ε.toAlgHom (φ.toAlgHom b)))
    (F : LInfHom (X.str.tensor 𝓑' X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor 𝓑' Y.str_ι).toPreLInfAlgebroid) :
    ∃ G : LInfHom (X.str.tensor 𝓑 X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor 𝓑 Y.str_ι).toPreLInfAlgebroid, G.map φ = F := by
  obtain ⟨e, he⟩ := exists_cotensorEquiv (X := X) (Y := Y) (h := h) 𝓑
  obtain ⟨e', he'⟩ := exists_cotensorEquiv (X := X) (Y := Y) (h := h) 𝓑'
  obtain ⟨𝓔, h𝓔⟩ := exists_dualBasis_of_projective X.dg.toGrModule hX
  obtain ⟨𝓝, h𝓝⟩ := Y.exists_isAcyclicKernel_cotensorLin h hφ ε hr hr₁ hrφ hrd
  obtain ⟨G, hG⟩ := LInfHom.exists_lift (Cdga.isFormAlgebra_ofComm k A).isNonneg 𝓔 ⟨b, h𝓔⟩ X.str_ι
    (Y.cotensor h 𝓑).str_ι (Y.isStrictHom_cotensorLin h φ) (Y.cotensorLin_surjective h hφ ε) h𝓝
    (e' F)
  refine ⟨e.symm G, LInfHom.ext_incS fun c ↦ ?_⟩
  rw [← bmapS_incS φ, LInfHom.map_spec, ← he, Equiv.apply_symm_apply, bmapS_incS, ← he', ← hG,
    cotensorIncl_cotensorLin]

/-- The algebra of the forms on a horn is not zero, because the horn has a vertex. -/
instance nontrivial_hornForms (n : ℕ) (i : Fin (n + 2)) : Nontrivial (hornForms k n i) :=
  (hornVertex k n i).toAlgHom.toRingHom.domain_nontrivial

omit [CharZero k] in
/-- **Extension from a horn.** Let `Y` be an `L∞`-algebroid over `A` without higher anchors, and let
`Λ` be the horn of the simplex `Δ ^ (n + 1)` with the vertex `i`. The restriction
`Y ⊠ Ω (Δ ^ (n + 1)) → Y ⊠ Ω (Λ)` is surjective. It is a strict morphism
(`HolFol.LInfAlgebroidCat.isStrictHom_cotensorLin`). The degrees and the module of `Y` are
arbitrary. -/
theorem cotensorLin_hornRestrict_surjective (h : Y.str.StrictAnchor) (n : ℕ) (i : Fin (n + 2)) :
    Function.Surjective (Y.cotensorLin h (hornRestrict k n i)) :=
  Y.cotensorLin_surjective h hornRestrict_surjective (hornVertex k n i)

/-- **The kernel of the restriction to a horn is acyclic.** Let `Y` be an `L∞`-algebroid over `A`
without higher anchors, and let `Λ` be the horn of the simplex `Δ ^ (n + 1)` with the vertex `i`.
Then the kernel of the restriction `Y ⊠ Ω (Δ ^ (n + 1)) → Y ⊠ Ω (Λ)` is acyclic. -/
theorem exists_isAcyclicKernel_cotensorLin_hornRestrict (h : Y.str.StrictAnchor) (n : ℕ)
    (i : Fin (n + 2)) :
    ∃ 𝓝 : FilModule (Cdga.ofComm k A) (Y.cotensor h (formCdga k (n + 1))).carrier,
      IsAcyclicKernel (Y.cotensor h (formCdga k (n + 1))).dg
        (Y.cotensorLin h (hornRestrict k n i)) 𝓝 :=
  Y.exists_isAcyclicKernel_cotensorLin h hornRestrict_surjective (hornVertex k n i)
    (isHomog_vertexHomotopy k (n + 1) i) (vertexHomotopy_one k (n + 1) i)
    (fun _ hb ↦ hornRestrict_vertexHomotopy hb) fun b ↦ by
      rw [vertexHomotopy_d_add, ← hornVertex_comp_hornRestrict]
      rfl

/-- **The mapping spaces are Kan complexes.** Let the module of `X` be projective with degrees which
are bounded above, and let `Y` have no higher anchors. Then the mapping space from `X` to `Y` is a
Kan complex. -/
theorem kanComplex_mapSSet [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) (h : Y.str.StrictAnchor) :
    SSet.KanComplex (mapSSet X.str_ι Y.str_ι) := by
  refine kanComplex_of_faces fun n i t ht ↦ ?_
  obtain ⟨F, hF⟩ := LInfHom.exists_of_horn (hs := X.str_ι) (hs' := Y.str_ι) i t ht
  obtain ⟨G, hG⟩ := exists_map_eq hX h hornRestrict_surjective (hornVertex k n i)
    (isHomog_vertexHomotopy k (n + 1) i) (vertexHomotopy_one k (n + 1) i)
    (fun b hb ↦ hornRestrict_vertexHomotopy hb)
    (fun b ↦ by
      rw [vertexHomotopy_d_add, ← hornVertex_comp_hornRestrict]
      rfl) F
  refine ⟨G, fun j ↦ ?_⟩
  change G.map (formPullback k (SimplexCategory.δ j.1)) = t j
  rw [← hornFace_comp_hornRestrict, LInfHom.map_comp, hG, hF]

/-! ### Homotopies as single edges -/

/-- In a Kan complex the equivalence relation which is generated by the edges is given by the
edges. -/
private theorem nonempty_edge_of_eqvGen {S : SSet.{u}} [SSet.KanComplex S] {x y : S _⦋0⦌}
    (h : Relation.EqvGen (fun x y ↦ Nonempty (SSet.Edge x y)) x y) : Nonempty (SSet.Edge x y) := by
  have key {x y : S _⦋0⦌} : Nonempty (SSet.Edge x y) ↔
      Nonempty (SSet.FundamentalGroupoid.mk x ⟶ SSet.FundamentalGroupoid.mk y) :=
    ⟨fun ⟨e⟩ ↦ ⟨SSet.FundamentalGroupoid.homMk e⟩,
      fun ⟨e⟩ ↦ ⟨(SSet.FundamentalGroupoid.homMk_surjective e).choose⟩⟩
  induction h with
  | rel x y h => exact h
  | refl x => exact key.2 ⟨𝟙 _⟩
  | symm x y _ h =>
    obtain ⟨e⟩ := key.1 h
    exact key.2 ⟨inv e⟩
  | trans x y z _ _ h h' =>
    obtain ⟨e⟩ := key.1 h
    obtain ⟨e'⟩ := key.1 h'
    exact key.2 ⟨e ≫ e'⟩

/-- **Homotopic morphisms are joined by one homotopy.** Let the module of `X` be projective with
degrees which are bounded above, and let `Y` have no higher anchors. Two `L∞`-morphisms from `X` to
`Y` are homotopic if and only if the mapping space has an edge from the first one to the second
one. -/
theorem homotopic_iff_nonempty_edge [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) (h : Y.str.StrictAnchor) {F G : X ⟶ Y} :
    Homotopic F G ↔ Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) := by
  refine ⟨fun hFG ↦ ?_, Homotopic.of_edge⟩
  have : SSet.KanComplex (sHom X Y) := kanComplex_mapSSet hX h
  refine nonempty_edge_of_eqvGen ?_
  induction hFG with
  | rel F G h => exact .rel _ _ h
  | refl F => exact .refl _
  | symm F G _ h => exact .symm _ _ h
  | trans F G H _ _ h h' => exact .trans _ _ _ h h'

/-- **Homotopy inverses with single homotopies.** Let `X` and `Y` be connective `L∞`-algebroids over
a commutative algebra `A` over a field of characteristic zero whose modules are projective over `A`.
For every weak equivalence `F : X → Y` there are a weak equivalence `G : Y → X`, *one* homotopy from
`F ∘ G` to the identity of `Y` and *one* homotopy from `G ∘ F` to the identity of `X`. These
homotopies are edges of the mapping spaces. -/
theorem IsWeakEquiv.exists_homotopyInverse_edge (hX : X.IsConnective) (hY : Y.IsConnective)
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier] {F : X ⟶ Y}
    (hF : IsWeakEquiv F) :
    ∃ G : Y ⟶ X, IsWeakEquiv G ∧
      Nonempty (SSet.Edge (homEquiv' Y Y (G ≫ F)) (homEquiv' Y Y (𝟙 Y))) ∧
      Nonempty (SSet.Edge (homEquiv' X X (F ≫ G)) (homEquiv' X X (𝟙 X))) := by
  obtain ⟨G, hG, h₁, h₂⟩ := hF.exists_homotopyInverse hX hY
  exact ⟨G, hG, (homotopic_iff_nonempty_edge hY.gr_eq_bot hY.strictAnchor).1 h₁,
    (homotopic_iff_nonempty_edge hX.gr_eq_bot hX.strictAnchor).1 h₂⟩

/-- **Weakly equivalent `L∞`-algebroids on projective modules are homotopy equivalent, with single
homotopies.** Let `X` and `Y` be connective `L∞`-algebroids over `A` whose modules are projective,
and let them be joined by a finite zigzag of weak equivalences between connective `L∞`-algebroids
over `A`, whose modules can be arbitrary. Then there are weak equivalences `F : X → Y` and
`G : Y → X`, *one* homotopy from `F ∘ G` to the identity of `Y` and *one* homotopy from `G ∘ F` to
the identity of `X`. -/
theorem WeaklyEquivalent.exists_homotopyEquiv_edge {hX : X.IsConnective} {hY : Y.IsConnective}
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier]
    (h : WeaklyEquivalent ⟨X, hX⟩ ⟨Y, hY⟩) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X), IsWeakEquiv F ∧ IsWeakEquiv G ∧
      Nonempty (SSet.Edge (homEquiv' Y Y (G ≫ F)) (homEquiv' Y Y (𝟙 Y))) ∧
      Nonempty (SSet.Edge (homEquiv' X X (F ≫ G)) (homEquiv' X X (𝟙 X))) := by
  obtain ⟨F, G, hF, hG, h₁, h₂⟩ := h.exists_homotopyEquiv
  exact ⟨F, G, hF, hG, (homotopic_iff_nonempty_edge hY.gr_eq_bot hY.strictAnchor).1 h₁,
    (homotopic_iff_nonempty_edge hX.gr_eq_bot hX.strictAnchor).1 h₂⟩

/-- **Resolutions are homotopy equivalent, with single homotopies.** For two resolutions `X` and `Y`
of the same module `𝔣` of derivations there are weak equivalences `F : X → Y` and `G : Y → X`, *one*
homotopy from `F ∘ G` to the identity of `Y` and *one* homotopy from `G ∘ F` to the identity of
`X`. -/
theorem IsResolution.exists_homotopyEquiv_edge {𝔣 : Submodule A (Derivation k A A)}
    (hX : X.IsResolution 𝔣) (hY : Y.IsResolution 𝔣) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X), IsWeakEquiv F ∧ IsWeakEquiv G ∧
      Nonempty (SSet.Edge (homEquiv' Y Y (G ≫ F)) (homEquiv' Y Y (𝟙 Y))) ∧
      Nonempty (SSet.Edge (homEquiv' X X (F ≫ G)) (homEquiv' X X (𝟙 X))) := by
  have := hX.projective
  have := hY.projective
  have hX' : X.IsConnective := hX.gr_eq_bot
  have hY' : Y.IsConnective := hY.gr_eq_bot
  obtain ⟨F, G, hF, hG, h₁, h₂⟩ := hX.exists_homotopyEquiv hY
  exact ⟨F, G, hF, hG, (homotopic_iff_nonempty_edge hY'.gr_eq_bot hY'.strictAnchor).1 h₁,
    (homotopic_iff_nonempty_edge hX'.gr_eq_bot hX'.strictAnchor).1 h₂⟩

end Kan

end LInfAlgebroidCat

/-! ### The simplicial category of connective `L∞`-algebroids -/

section Simplicial

variable (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The **connective** `L∞`-algebroids over `A`: the `L∞`-algebroids whose elements have negative
degree in the shifted grading, that is, nonnegative homological degree. -/
def isConnective : ObjectProperty (LInfAlgebroidCat.{u} (Cdga.ofComm k A)) :=
  fun X ↦ X.IsConnective

/-- The category of the connective `L∞`-algebroids over `A` and the `L∞`-morphisms. As a full
subcategory of a simplicial category it is a simplicial category with the same mapping spaces. -/
abbrev ConnectiveAlgebroid : Type (u + 1) := (isConnective k A).FullSubcategory

/-- The connective `L∞`-algebroids over `A` whose module is projective over `A`. Since the module is
the direct sum of its parts of fixed degree, this means that the part of every degree is
projective. -/
def isProjective : ObjectProperty (ConnectiveAlgebroid k A) :=
  fun X ↦ Module.Projective A X.obj.carrier

/-- The category of the connective `L∞`-algebroids over `A` with projective modules and the
`L∞`-morphisms. It is also a simplicial category with the same mapping spaces. -/
abbrev ProjectiveAlgebroid : Type (u + 1) := (isProjective k A).FullSubcategory

/-- The **geometric** `L∞`-algebroids over `A`: the connective `L∞`-algebroids whose parts of fixed
degree are finitely generated projective modules over `A`. The degrees need not be bounded. If `A`
is the algebra of smooth functions on a manifold, then these parts are modules of sections of vector
bundles. -/
def isGeometric : ObjectProperty (ProjectiveAlgebroid k A) :=
  fun X ↦ X.obj.obj.IsDegreewiseFinite

/-- The category of the geometric `L∞`-algebroids over `A` and the `L∞`-morphisms. It is also a
simplicial category with the same mapping spaces. -/
abbrev GeometricAlgebroid : Type (u + 1) := (isGeometric k A).FullSubcategory

variable {k A}

instance (X : ProjectiveAlgebroid k A) : Module.Projective A X.obj.obj.carrier := X.property

/-- **The mapping spaces from an `L∞`-algebroid with a projective module are Kan complexes.** Here
`X` and `Y` are connective, the module of `X` is projective, and the module of `Y` is arbitrary. -/
instance kanComplex_sHom_of_projective (X : ProjectiveAlgebroid k A) (Y : ConnectiveAlgebroid k A) :
    SSet.KanComplex (sHom X.obj Y) :=
  LInfAlgebroidCat.kanComplex_mapSSet X.obj.property.gr_eq_bot Y.property.strictAnchor

/-- **The simplicial category of the connective `L∞`-algebroids over `A` with projective modules is
locally Kan**: all its mapping spaces are Kan complexes. This is the hypothesis of the theorem that
the homotopy coherent nerve of a simplicial category is an `∞`-category. The nerve itself is not
considered here. -/
instance kanComplex_sHom (X Y : ProjectiveAlgebroid k A) : SSet.KanComplex (sHom X Y) :=
  kanComplex_sHom_of_projective X Y.obj

/-- The simplicial category of the geometric `L∞`-algebroids over `A` is locally Kan. -/
instance kanComplex_sHom_of_geometric (X Y : GeometricAlgebroid k A) : SSet.KanComplex (sHom X Y) :=
  kanComplex_sHom X.obj Y.obj

end Simplicial

end HolFol
