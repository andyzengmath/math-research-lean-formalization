module

public import GlobalResolutions.ChainTensor
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Cochain forms as chain complexes

The embedding `r ↦ -r` preserves the form differential. The sign in the
tensor differential comes from the chain tensor in `ChainTensor`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

namespace GlobalResolutions.Poly

variable {C D : CochainComplex (ModuleCat.{0} ℝ) ℕ}

/-- Put the term of form degree `r` in chain degree `-r`, extending by zero. -/
def regrade : CochainComplex (ModuleCat.{0} ℝ) ℕ ⥤ ChainComplex (ModuleCat.{0} ℝ) ℤ :=
  ComplexShape.embeddingDownNat.op.extendFunctor _

instance : regrade.Additive := by
  unfold regrade
  infer_instance

/-- Identification with the original module of forms. -/
def regradeXIso (C : CochainComplex (ModuleCat.{0} ℝ) ℕ) (r : ℕ) :
    (regrade.obj C).X (-(r : ℤ)) ≅ C.X r :=
  C.extendXIso ComplexShape.embeddingDownNat.op rfl

theorem regrade_d (C : CochainComplex (ModuleCat.{0} ℝ) ℕ) (r s : ℕ) :
    (regrade.obj C).d (-(r : ℤ)) (-(s : ℤ)) =
      (regradeXIso C r).hom ≫ C.d r s ≫ (regradeXIso C s).inv :=
  C.extend_d_eq ComplexShape.embeddingDownNat.op rfl rfl

theorem regrade_map_f (f : C ⟶ D) (r : ℕ) :
    (regrade.map f).f (-(r : ℤ)) =
      (regradeXIso C r).hom ≫ f.f r ≫ (regradeXIso D r).inv :=
  extendMap_f f ComplexShape.embeddingDownNat.op rfl

theorem regrade_map_f_zero (f : C ⟶ D) :
    (regrade.map f).f 0 = (regradeXIso C 0).hom ≫ f.f 0 ≫ (regradeXIso D 0).inv :=
  regrade_map_f f 0

theorem isZero_regrade_X (C : CochainComplex (ModuleCat.{0} ℝ) ℕ) (i : ℤ) (hi : 0 < i) :
    IsZero ((regrade.obj C).X i) :=
  C.isZero_extend_X ComplexShape.embeddingDownNat.op i (by intro r; dsimp; omega)

/-- Epimorphisms remain epic at the reindexed terms and at all zero terms. -/
theorem regrade_epi (f : C ⟶ D) [Epi f] : Epi (regrade.map f) := by
  refine epi_of_epi_f _ fun i => ?_
  by_cases hi : 0 < i
  · exact (isZero_regrade_X D i hi).epi _
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, i = -(r : ℤ) := ⟨(-i).toNat, by omega⟩
    rw [regrade_map_f]
    infer_instance

instance : regrade.PreservesEpimorphisms where
  preserves f := regrade_epi f

section DegreeZero

variable (C : CochainComplex (ModuleCat.{0} ℝ) ℕ) (x : C.X 0) (hx : C.d 0 1 x = 0)

/-- Constant extension along a closed degree-zero form. -/
def formUnit : HomologicalComplex.tensorUnit (ModuleCat.{0} ℝ) (.down ℤ) ⟶ regrade.obj C :=
  mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ x) ≫
    (regradeXIso C 0).inv) (by
      intro i hi
      obtain rfl : i = -1 := by change i + 1 = 0 at hi; omega
      have h : ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ x) ≫ C.d 0 1 = 0 := by
        ext
        simp [hx]
      erw [regrade_d C 0 1, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, h, zero_comp])

/-- Any linear functional in degree zero is a chain map to the ground field. -/
def formEval (ev : C.X 0 →ₗ[ℝ] ℝ) :
    regrade.obj C ⟶ HomologicalComplex.tensorUnit (ModuleCat.{0} ℝ) (.down ℤ) :=
  mkHomToSingle ((regradeXIso C 0).hom ≫ ModuleCat.ofHom ev) (by
    intro i hi
    change 0 + 1 = i at hi
    exact (isZero_regrade_X C i (by omega)).eq_of_src _ _)

theorem formUnit_f_zero :
    (formUnit C x hx).f 0 = (singleObjXSelf (.down ℤ) 0 (𝟙_ (ModuleCat.{0} ℝ))).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ x) ≫ (regradeXIso C 0).inv :=
  mkHomFromSingle_f _ _

theorem formEval_f_zero (ev : C.X 0 →ₗ[ℝ] ℝ) :
    (formEval C ev).f 0 = ((regradeXIso C 0).hom ≫ ModuleCat.ofHom ev) ≫
      (singleObjXSelf (.down ℤ) 0 (𝟙_ (ModuleCat.{0} ℝ))).inv :=
  mkHomToSingle_f _ _

theorem formUnit_eval (ev : C.X 0 →ₗ[ℝ] ℝ) (h : ev x = 1) :
    formUnit C x hx ≫ formEval C ev = 𝟙 _ := by
  have h' : ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ x) ≫ ModuleCat.ofHom ev = 𝟙 _ := by
    ext
    simp [h]
  apply from_single_hom_ext
  simp only [comp_f, id_f, formUnit_f_zero, formEval_f_zero,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ModuleCat.ofHom _), h', Category.id_comp, Iso.hom_inv_id]

end DegreeZero

theorem formUnit_naturality (f : C ⟶ D) (x : C.X 0) (hx : C.d 0 1 x = 0)
    (y : D.X 0) (hy : D.d 0 1 y = 0) (h : f.f 0 x = y) :
    formUnit C x hx ≫ regrade.map f = formUnit D y hy := by
  have h' : ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ x) ≫ f.f 0 =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ y) := by
    ext
    simp [h]
  apply from_single_hom_ext
  simp only [comp_f, formUnit_f_zero, regrade_map_f_zero,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ModuleCat.ofHom _), h']

theorem formEval_naturality (f : C ⟶ D) (ev : D.X 0 →ₗ[ℝ] ℝ) :
    regrade.map f ≫ formEval D ev = formEval C (ev.comp (f.f 0).hom) := by
  apply to_single_hom_ext
  simp only [comp_f, formEval_f_zero, regrade_map_f_zero, Category.assoc,
    Iso.inv_hom_id_assoc, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom]

end GlobalResolutions.Poly
