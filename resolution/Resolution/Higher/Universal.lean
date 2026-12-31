module

public import Resolution.Higher.Complex

/-!
# The universal property

Let `F` be a finite exact complex of free modules over a commutative algebra `R` over a field of
characteristic zero, with an independent frame of derivations of `R` and a structure of an
`L∞`-algebroid. Let `L` be the module of derivations that is the image of the anchor. The complex
with this structure is a geometric resolution of `L` in the sense of the library `HolFol`: it is an
`L∞`-algebroid on graded projective modules in negative degrees, and the complex with the anchor as
augmentation is exact.

Therefore the structure is universal for `L`: from every `L∞`-algebroid on graded projective modules
in negative degrees whose anchor takes values in `L` there is an `L∞`-morphism to it
(`HolFol.LInfAlgebroidCat.IsResolution.nonempty_hom`), and the simplicial set of these morphisms,
whose simplices have coefficients in the polynomial forms on the standard simplices, is a
contractible Kan complex (`HolFol.LInfAlgebroidCat.IsResolution.isContractibleKan_mapSSet`).
-/

@[expose] public section

noncomputable section

open HolFol HolFol.GSym

namespace Resolution

namespace FreeComplex

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {F : FreeComplex R}
  {D : Fin (F.rank 0) → Derivation k R R} {s : LInfAlgebroid (F.gradedModule k)}

/-- An exact complex with a structure of an `L∞`-algebroid, as an object of the category of
`L∞`-algebroids over `R`. -/
abbrev IsAlgebroid.toCat (hs : F.IsAlgebroid D s) (ex : F.Exact) :
    LInfAlgebroidCat (Cdga.ofComm k R) where
  carrier := F.Total
  dg := F.dgModule k ex.d_mul_d
  str := s
  str_ι := hs.differential

/-- **Structures on exact complexes are geometric resolutions.** Let the complex `F` be exact, and
let its frame of derivations be independent. With every structure of an `L∞`-algebroid, `F` is a
geometric resolution of the image of its anchor. -/
theorem IsAlgebroid.isResolution (hs : F.IsAlgebroid D s) (ex : F.Exact)
    (indep : LinearIndependent R D) :
    (hs.toCat ex).IsResolution (LinearMap.range (F.anchor D)) where
  projective := inferInstanceAs (Module.Projective R F.Total)
  gr_eq_bot _ := F.degreePart_eq_bot_of_nonneg k
  range_anchor := congrArg LinearMap.range hs.anchor
  exact x dx hx := by
    refine ex.exists_differential_eq ((F.rangeRestrict_anchor_eq_zero_iff indep x).1 ?_) dx
    exact Subtype.ext ((DFunLike.congr_fun hs.anchor x).symm.trans hx)

end FreeComplex

end Resolution
