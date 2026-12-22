module

public import CohesiveK.HeartLimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The abelian heart and its exact sequences

For every horizontal map use the induced actions on the kernel, image and
cokernel. The resulting abelian structure has exactly the short exact
sequences used in the presentation of the integral group.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open CategoryTheory CategoryTheory.Limits Function

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}
  {X Y Z : Rep P}

section

variable (f : X ⟶ Y)

abbrev kernelIn : X.sub f.val.ker (horizontal f).ker ⟶ X :=
  ⟨f.val.ker.subtype, sub_hom (horizontal f).ker⟩

abbrev cokernelOut : Y ⟶ Y.factor f.val.range (horizontal f).range :=
  ⟨f.val.range.mkQ, factor_hom (horizontal f).range⟩

abbrev imageOut : X ⟶ Y.sub f.val.range (horizontal f).range :=
  ⟨f.val.rangeRestrict, fun a x ↦ Subtype.ext (horizontal f a x)⟩

abbrev imageIn : Y.sub f.val.range (horizontal f).range ⟶ Y :=
  ⟨f.val.range.subtype, sub_hom (horizontal f).range⟩

theorem kernel_exact : Exact (kernelIn f).val f.val :=
  LinearMap.exact_iff.mpr f.val.ker.range_subtype.symm

theorem cokernel_exact : Exact f.val (cokernelOut f).val :=
  LinearMap.exact_iff.mpr f.val.range.ker_mkQ

theorem imageOut_exact : Exact (kernelIn f).val (imageOut f).val :=
  LinearMap.exact_iff.mpr (f.val.ker_rangeRestrict.trans f.val.ker.range_subtype.symm)

theorem imageIn_exact : Exact (imageIn f).val (cokernelOut f).val :=
  LinearMap.exact_iff.mpr (f.val.range.ker_mkQ.trans f.val.range.range_subtype.symm)

/-- The image is both the cokernel of the kernel and the kernel of the cokernel. -/
def factorization : Abelian.AbelianStruct f where
  kernelFork := KernelFork.ofι (kernelIn f) (exact_comp (kernel_exact f))
  isLimitKernelFork := kernelLimit (kernel_exact f) f.val.ker.subtype_injective
  cokernelCofork := CokernelCofork.ofπ (cokernelOut f) (exact_comp (cokernel_exact f))
  isColimitCokernelCofork := cokernelColimit (cokernel_exact f) f.val.range.mkQ_surjective
  image := Y.sub f.val.range (horizontal f).range
  imageπ := imageOut f
  ι_imageπ := exact_comp (imageOut_exact f)
  imageIsCokernel := cokernelColimit (imageOut_exact f)
    (LinearMap.range_eq_top.mp f.val.range_rangeRestrict)
  imageι := imageIn f
  imageι_π := exact_comp (imageIn_exact f)
  imageIsKernel := kernelLimit (imageIn_exact f) f.val.range.subtype_injective
  fac := rfl

instance abelian (P : Set (FreeAlgebra k ι)) : Abelian (Rep P) := by
  have := finiteProducts P
  exact Abelian.mk' fun _ _ f ↦ ⟨factorization f⟩

theorem mono_iff_injective : Mono f ↔ Injective f.val := by
  refine ⟨fun _ ↦ ?_, mono_of_injective f⟩
  have hz : kernelIn f = 0 := (cancel_mono f).mp
    ((exact_comp (kernel_exact f)).trans (Limits.zero_comp).symm)
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact DFunLike.congr_fun (congrArg Subtype.val hz) (⟨x, hx⟩ : f.val.ker)

theorem epi_iff_surjective : Epi f ↔ Surjective f.val := by
  refine ⟨fun _ ↦ ?_, epi_of_surjective f⟩
  have hz : cokernelOut f = 0 := (cancel_epi f).mp
    ((exact_comp (cokernel_exact f)).trans (Limits.comp_zero).symm)
  intro y
  exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun (congrArg Subtype.val hz) y)

end

/-- Categorical short exactness is detected on the underlying vector spaces. -/
theorem shortExact_iff (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0) :
    (ShortComplex.mk i p w).ShortExact ↔
      Injective i.val ∧ Exact i.val p.val ∧ Surjective p.val := by
  constructor
  · intro h
    refine ⟨(mono_iff_injective i).mp h.mono_f, ?_, (epi_iff_surjective p).mp h.epi_g⟩
    obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' h.fIsKernel (kernelIn p)
      (exact_comp (kernel_exact p))
    intro y
    constructor
    · intro hy
      let z : p.val.ker := ⟨y, hy⟩
      exact ⟨g.val z, DFunLike.congr_fun (congrArg Subtype.val hg) z⟩
    · rintro ⟨x, rfl⟩
      exact (comp_zero_iff i p).mp w x
  · rintro ⟨inj, e, surj⟩
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.mk i p w).exact_of_f_is_kernel (kernelLimit e inj))
      (mono_of_injective i inj) (epi_of_surjective p surj)

/-- The heart presentation uses precisely all short exact sequences of this
abelian category, including those without horizontal splittings. -/
theorem shortExact_iff_categorical :
    ShortExact X Y Z ↔ ∃ (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact := by
  constructor
  · rintro ⟨i, p, hi, hp, inj, e, surj⟩
    let a : X ⟶ Y := ⟨i, hi⟩
    let b : Y ⟶ Z := ⟨p, hp⟩
    have w := exact_comp (i := a) (p := b) e
    exact ⟨a, b, w, (shortExact_iff a b w).mpr ⟨inj, e, surj⟩⟩
  · rintro ⟨i, p, w, h⟩
    exact ⟨i.val, p.val, horizontal i, horizontal p, (shortExact_iff i p w).mp h⟩

end CohesiveK.Rep
