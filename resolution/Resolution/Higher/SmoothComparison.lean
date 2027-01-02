module

public import Resolution.Analysis.Taylor
public import Resolution.Higher.Comparison
public import Resolution.Higher.ComplexBaseChange

/-!
# Comparison of homogeneous structures over the smooth functions on a tube

Let `F` be an involutive module of vector fields on a tube, and let `K` be a finite homogeneous
resolution of `F`. The terms of `K` are free modules over the polynomials in the normal variables
with smooth coefficients. For an open set `U` of the tube they define free modules over the smooth
functions on `U`. Proposition 8.1 of the paper gives the structure of an `L∞`-algebroid on the
complex over the smooth functions whose operations have the normal weight zero: the coefficients of
the brackets of frame elements are polynomials in the normal variables with smooth coefficients, and
they are homogeneous of the degrees that are given by the weights
(`GradedComplex.IsHomogeneousStructureOn`, `GradedComplex.hasWeight_on_iff`).

Remark 8.2 asks whether the comparison morphisms and the homotopies between such structures can be
chosen with weight zero. Let `U` contain the zero section. This file proves that they can, for two
homogeneous resolutions of the same module on the same tube with the same normal coordinates, hence
with the same Euler field.

* `GradedComplex.IsHomogeneousStructureOn.exists_weightZero_hom`: there is an `L∞`-morphism of
  weight zero between any two such structures. It is linear over the smooth functions on `U`, and
  its coefficients are polynomials in the normal variables with smooth coefficients.
* `GradedComplex.IsHomogeneousStructureOn.weightZeroHomotopic_of_isWeightZeroOn`: any two
  morphisms of weight zero are homotopic with weight zero.
* `GradedComplex.IsHomogeneousStructureOn.exists_weightZero_equivalence`: so the homogeneous
  structure is unique up to homotopy equivalences of weight zero.
* `GradedComplex.IsHomogeneousStructureOn.isContractibleKan_weightZeroMaps`: the space of all
  morphisms of weight zero is a contractible Kan complex.
* `GradedComplex.IsHomogeneousStructureOn.exists_isWeightZeroOn_homotopic`: every `L∞`-morphism
  between the two structures, of arbitrary weights, is homotopic to one of weight zero.

These results follow from the results over the polynomials in `Resolution.Higher.Comparison`. A
homogeneous structure over the smooth functions on `U` is the extension of a unique homogeneous
structure over the polynomials (`GradedComplex.IsHomogeneousStructureOn.existsUnique_extends`), and
the same holds for the morphisms of weight zero. Conversely, morphisms and homotopies over the
polynomials extend to the smooth functions on every open set of the tube.

The parameter space is an open set `V` of a finite-dimensional vector space, that is, one chart, and
the terms of the resolutions are free modules with homogeneous frames. The comparison of structures
on different Euler tubes or for different normal coordinates is not treated.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TopologicalSpace
open scoped Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e : ℕ}
  {U : Opens (E × Coord c)}

/-- If `U` contains the zero section over `V`, then a polynomial with smooth coefficients is
determined by the function that it defines on `U`. -/
theorem toSmooth_injective [FiniteDimensional ℝ E] (hU : ∀ x ∈ U, x.1 ∈ V)
    (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) : Function.Injective (toSmooth hU) := fun P Q h ↦
  MvPolynomial.coe_injective _ _ (by rw [← taylor_toSmooth zero hU, h, taylor_toSmooth zero hU])

namespace GradedComplex

variable (hU : ∀ x ∈ U, x.1 ∈ V)

/-- The elements of weight `d` of the complex over the smooth functions on an open set `U` of the
tube: the images of the elements of weight `d` over the polynomials. -/
def weightPartOn (K : GradedComplex V c) (d : ℤ) : Submodule ℝ (K.freeOn hU).Total :=
  (K.free.weightPart K.weight ℝ d).map (K.free.totalMap (toSmooth hU))

/-- An element over the smooth functions on `U` has the weight `d` if and only if the coefficient of
every frame element of weight `w` is the restriction to `U` of a homogeneous polynomial of degree
`d - w` in the normal variables with smooth coefficients. -/
theorem mem_weightPartOn {K : GradedComplex V c} {d : ℤ} {x : (K.freeOn hU).Total} :
    x ∈ K.weightPartOn hU d ↔ ∀ (i : ℕ) (b : Fin (K.rank (i + 1))),
      ∃ P ∈ polyPiece ℝ (smoothOn V) c (d - K.weight (i + 1) b), x i b = toSmooth hU P :=
  FreeComplex.mem_map_weightPart (F := K.free) (w := K.weight)

/-- The components of given degree of an element of weight `d` have the weight `d`. -/
theorem compatible_weightPartOn (K : GradedComplex V c) :
    Compatible (K.weightPartOn hU) ((K.freeOn hU).gradedModule ℝ).gr :=
  (K.free.compatible_weightPart K.weight).symm.map
    (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem

/-- **Homogeneous structures over the smooth functions.** Let `K` be a homogeneous resolution of the
module `F` of vector fields, and let `U` be an open set of the tube. The structure `T` of an
`L∞`-algebroid on the terms of `K` over the smooth functions on `U` is homogeneous if it has the
given differential and anchor and if all its brackets have weight zero. By
`GradedComplex.hasWeight_on_iff`, the last condition says that the coefficients of the brackets of
frame elements are homogeneous polynomials in the normal variables of the degrees that are given by
the weights, with smooth coefficients. -/
structure IsHomogeneousStructureOn (β : Module.Basis (Fin e) ℝ E) (F : FieldModule E c)
    (K : GradedComplex V c) (e₀ : Fin (e + c) ≃ Fin (K.rank 0))
    (T : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ)) : Prop
    extends K.IsHomogeneousResolution β F e₀ where
  /-- The unary bracket of `T` is the differential, and the anchor is given by the first matrix. -/
  isAlgebroid : (K.freeOn hU).IsAlgebroid (smoothFrame β U ∘ e₀.symm) T
  /-- All brackets of `T` have weight zero. -/
  hasWeight : HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K.weightPartOn hU) 0
    T.q

/-- An `L∞`-morphism between structures over the smooth functions on `U` has weight zero if all its
Taylor coefficients have weight zero: the value on elements of the weights `D₁, …, Dₙ` has the
weight `D₁ + ⋯ + Dₙ`. -/
def IsWeightZeroOn {K K' : GradedComplex V c} {T : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ)}
    {T' : LInfAlgebroid ((K'.freeOn hU).gradedModule ℝ)}
    (Φ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid) : Prop :=
  HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K'.weightPartOn hU) 0 Φ.F

variable {hU} {β : Module.Basis (Fin e) ℝ E} {F : FieldModule E c} {K K' : GradedComplex V c}
  {e₀ : Fin (e + c) ≃ Fin (K.rank 0)} {e₀' : Fin (e + c) ≃ Fin (K'.rank 0)}
  {S : LInfAlgebroid (K.free.gradedModule ℝ)} {S' : LInfAlgebroid (K'.free.gradedModule ℝ)}
  {T : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ)}
  {T' : LInfAlgebroid ((K'.freeOn hU).gradedModule ℝ)}

/-- A homogeneous resolution is exact over the smooth functions on every open set of the tube. -/
theorem IsHomogeneousResolution.freeOn_exact (hK : K.IsHomogeneousResolution β F e₀)
    (hU : ∀ x ∈ U, x.1 ∈ V) : (K.freeOn hU).Exact :=
  have := β.finiteDimensional_of_finite
  K.exact_toSmooth hU fun _ ↦ hK.smoothExact _ _

/-- **The weight of an operation with smooth coefficients.** A multilinear operation over the smooth
functions on `U` has the weight `v` if and only if its coefficients on frame elements are the
restrictions to `U` of homogeneous polynomials in the normal variables with smooth coefficients. The
coefficient of a frame element of weight `w'` in the value on frame elements of the weights
`w₁, …, wₙ` has the degree `v + w₁ + ⋯ + wₙ - w'`, and it vanishes if this number is negative. -/
theorem hasWeight_on_iff {m v : ℤ}
    {f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total}
    (hf : IsLin ((K.freeOn hU).gradedModule ℝ) m f) :
    HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K'.weightPartOn hU) v f ↔
      ∀ (n : ℕ) (x : Fin n → Σ i, Fin (K.rank (i + 1))) (i : ℕ) (b : Fin (K'.rank (i + 1))),
        ∃ P ∈ polyPiece ℝ (smoothOn V) c
            (v + ∑ j, K.weight ((x j).1 + 1) (x j).2 - K'.weight (i + 1) b),
          nary ((K.freeOn hU).gradedModule ℝ).gr f (fun j ↦ (K.freeOn hU).frameElement (x j)) i b =
            toSmooth hU P :=
  FreeComplex.hasWeight_map_iff (F := K.free) (F' := K'.free) (w := K.weight) (w' := K'.weight) hf

/-- The homogeneity of a structure is preserved by the extension to the smooth functions on `U`. -/
theorem IsHomogeneousStructure.isHomogeneousStructureOn (hS : K.IsHomogeneousStructure β F e₀ S)
    (hT : (K.freeOn hU).IsAlgebroid (smoothFrame β U ∘ e₀.symm) T)
    (h : K.free.Extends (toSmooth hU) S T) : K.IsHomogeneousStructureOn hU β F e₀ T :=
  ⟨hS.toIsHomogeneousResolution, hT, HasWeight.of_extends (K.free.compatible_weightPart K.weight)
    (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem
    (fun c ↦ (h.map_q c).symm)
    hS.hasWeight⟩

/-- The extension of an `L∞`-morphism of weight zero to the smooth functions on `U` has weight
zero. -/
theorem IsWeightZero.isWeightZeroOn {Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid}
    (hΦ : IsWeightZero Φ) {Φ' : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid}
    (h : FreeComplex.HomExtends Φ Φ') : IsWeightZeroOn hU Φ' :=
  HasWeight.of_extends (K.free.compatible_weightPart K.weight)
    (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem h hΦ

/-- **Existence of homogeneous structures over the smooth functions** (Proposition 8.1). Let `F` be
a module of vector fields that is closed under the Lie bracket at the points of the zero section,
and let `K` be a homogeneous resolution of `F`. Then for every open set `U` of the tube there is a
homogeneous structure on `K` over the smooth functions on `U`. -/
theorem IsHomogeneousResolution.exists_isHomogeneousStructureOn
    (hK : K.IsHomogeneousResolution β F e₀) (inv : ∀ s : V, InvolutiveAt F ((s : E), 0))
    (hU : ∀ x ∈ U, x.1 ∈ V) : ∃ T : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ),
      K.IsHomogeneousStructureOn hU β F e₀ T := by
  obtain ⟨S, hS⟩ := hK.exists_isHomogeneousStructure inv
  obtain ⟨T, ⟨hT, h⟩, -⟩ := hS.isAlgebroid.existsUnique_baseChange
    (fun a ↦ smoothFrame_toSmooth β hU (e₀.symm a)) hS.isWeightedFrame.independent
    hS.isWeightedFrame.comm fun _ _ ↦ lie_smoothFrame β U _ _
  exact ⟨T, hS.isHomogeneousStructureOn hT h⟩

namespace IsHomogeneousStructureOn

/-- **Homogeneous structures come from the polynomials.** Let `U` contain the zero section over `V`.
Then every homogeneous structure over the smooth functions on `U` is the extension of exactly one
homogeneous structure over the polynomials in the normal variables with smooth coefficients. -/
theorem existsUnique_extends (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) :
    ∃! S : LInfAlgebroid (K.free.gradedModule ℝ),
      K.IsHomogeneousStructure β F e₀ S ∧ K.free.Extends (toSmooth hU) S T := by
  have := β.finiteDimensional_of_finite
  have inj := toSmooth_injective hU zero
  have hj := (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem
  have hc := K.free.compatible_weightPart K.weight (k := ℝ)
  obtain ⟨S, ⟨hS, h⟩, unique⟩ := FreeComplex.existsUnique_extends_of_mem_range (F := K.free) inj
    (fun a ↦ smoothFrame_toSmooth β hU a) hT.isAlgebroid (hT.hasWeight.apply_mem_range hc hj)
  exact ⟨S, ⟨⟨hT.toIsHomogeneousResolution, hS, HasWeight.restrict hj
    (FreeComplex.totalMap_injective inj K.free) (fun c ↦ (h.map_q c).symm) hT.hasWeight⟩, h⟩,
    fun S' hS' ↦ unique S' ⟨hS'.1.isAlgebroid, hS'.2⟩⟩

/-- **Homotopies of weight zero over the smooth functions.** There is an `L∞`-morphism between the
scalar extensions of the two structures to the polynomial forms on the interval all of whose Taylor
coefficients have weight zero, where the coordinate `t` of the interval and its differential have
the weight zero, and whose restrictions to the endpoints of the interval are `Φ₀` and `Φ₁`
(`WeightZeroHomotopic`). -/
def WeightZeroHomotopic (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T')
    (Φ₀ Φ₁ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid) : Prop :=
  Resolution.WeightZeroHomotopic
    (𝓦 := (K.freeOn hU).dgModule ℝ (FreeComplex.baseChange_d_mul_d hT.free_exact.d_mul_d))
    (𝓦' := (K'.freeOn hU).dgModule ℝ (FreeComplex.baseChange_d_mul_d hT'.free_exact.d_mul_d))
    (K.weightPartOn hU) (K'.weightPartOn hU) hT.isAlgebroid.differential
    hT'.isAlgebroid.differential Φ₀ Φ₁

/-- **Homotopies over the smooth functions** between `L∞`-morphisms `Φ₀` and `Φ₁` of homogeneous
structures, of arbitrary weights: the edges in the space of all `L∞`-morphisms (`Homotopic`). -/
def Homotopic (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T')
    (Φ₀ Φ₁ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid) : Prop :=
  Resolution.Homotopic
    (𝓦 := (K.freeOn hU).dgModule ℝ (FreeComplex.baseChange_d_mul_d hT.free_exact.d_mul_d))
    (𝓦' := (K'.freeOn hU).dgModule ℝ (FreeComplex.baseChange_d_mul_d hT'.free_exact.d_mul_d))
    hT.isAlgebroid.differential hT'.isAlgebroid.differential Φ₀ Φ₁

/-- **The space of morphisms of weight zero over the smooth functions.** Its `n`-simplices are the
`L∞`-morphisms between the scalar extensions of the two structures to the polynomial forms on the
`n`-simplex all of whose Taylor coefficients have weight zero, where the forms have the weight zero.
It is a simplicial subset of the space of all `L∞`-morphisms, and its edges are the homotopies of
weight zero (`weightZeroHomotopic_iff_nonempty_edge`). -/
def weightZeroMaps (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') :
    (mapSSet
      (𝓦 := (K.freeOn hU).dgModule ℝ (FreeComplex.baseChange_d_mul_d hT.free_exact.d_mul_d))
      (𝓦' := (K'.freeOn hU).dgModule ℝ (FreeComplex.baseChange_d_mul_d hT'.free_exact.d_mul_d))
      hT.isAlgebroid.differential hT'.isAlgebroid.differential).Subcomplex :=
  Resolution.weightZeroMaps (K.weightPartOn hU) (K'.weightPartOn hU) _ _
    (K.compatible_weightPartOn hU)

/-- **Extension of morphisms to the smooth functions.** Let `T` and `T'` be the extensions of two
homogeneous structures `S` and `S'` to the smooth functions on an open set `U` of the tube. Then
every `L∞`-morphism from `S` to `S'` extends in exactly one way to an `L∞`-morphism from `T` to
`T'`. If the given morphism has weight zero, then so does its extension
(`GradedComplex.IsWeightZero.isWeightZeroOn`). -/
theorem existsUnique_homExtends (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S') (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') (h : K.free.Extends (toSmooth hU) S T)
    (h' : K'.free.Extends (toSmooth hU) S' T')
    (Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid) :
    ∃! Φ' : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid, FreeComplex.HomExtends Φ Φ' := by
  have hP := isWeightedFrame_polyFrame (V := V) (c := c) β
  exact FreeComplex.existsUnique_homExtends (F := K.free) (G := K'.free) (smoothFrame_toSmooth β hU)
    hP.independent hP.comm (lie_smoothFrame β U) hS.isAlgebroid hS'.isAlgebroid hT.isAlgebroid
    hT'.isAlgebroid h h' Φ

/-- **Morphisms of weight zero come from the polynomials.** Let `U` contain the zero section over
`V`, and let `T` and `T'` be the extensions of two homogeneous structures `S` and `S'` to the smooth
functions on `U`. Then every `L∞`-morphism of weight zero from `T` to `T'` is the extension of an
`L∞`-morphism of weight zero from `S` to `S'`. -/
theorem exists_homExtends_of_isWeightZeroOn [FiniteDimensional ℝ E]
    (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) (h : K.free.Extends (toSmooth hU) S T)
    (h' : K'.free.Extends (toSmooth hU) S' T')
    {Φ' : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid} (hΦ' : IsWeightZeroOn hU Φ') :
    ∃ Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid,
      IsWeightZero Φ ∧ FreeComplex.HomExtends Φ Φ' := by
  have inj := toSmooth_injective hU zero
  have hj := (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem
  have hc := K.free.compatible_weightPart K.weight (k := ℝ)
  obtain ⟨Φ, hΦ⟩ := FreeComplex.exists_homExtends_of_mem_range (F := K.free) (G := K'.free) inj h
    h' Φ' (HasWeight.apply_mem_range hc hj hΦ')
  exact ⟨Φ, HasWeight.restrict hj (FreeComplex.totalMap_injective inj K'.free) hΦ hΦ', hΦ⟩

/-- Let `T` and `T'` be the extensions of two homogeneous structures `S` and `S'` to the smooth
functions on `U`. Then the extensions of two `L∞`-morphisms from `S` to `S'` that are homotopic with
weight zero are homotopic with weight zero. -/
theorem weightZeroHomotopic_of_homExtends (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S') (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') (h : K.free.Extends (toSmooth hU) S T)
    (h' : K'.free.Extends (toSmooth hU) S' T')
    {Φ₀ Φ₁ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid}
    (H : hS.WeightZeroHomotopic hS' Φ₀ Φ₁)
    {Φ₀' Φ₁' : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid}
    (h₀ : FreeComplex.HomExtends Φ₀ Φ₀') (h₁ : FreeComplex.HomExtends Φ₁ Φ₁') :
    hT.WeightZeroHomotopic hT' Φ₀' Φ₁' := by
  have hP := isWeightedFrame_polyFrame (V := V) (c := c) β
  exact FreeComplex.weightZeroHomotopic_of_homExtends (F := K.free) (G := K'.free)
    (smoothFrame_toSmooth β hU) hP.independent hP.comm (lie_smoothFrame β U) hS.isAlgebroid
    hS'.isAlgebroid hT.isAlgebroid hT'.isAlgebroid h h' hS.free_exact.d_mul_d
    hS'.free_exact.d_mul_d (K.free.compatible_weightPart K.weight) H h₀ h₁

/-- **Comparison morphisms of weight zero over the smooth functions** (the first question of
Remark 8.2, for one tube). Let `U` be an open set of the tube that contains the zero section over
`V`. Let `T` and `T'` be homogeneous structures over the smooth functions on `U` on two finite
homogeneous resolutions of the same module of vector fields, for the same normal coordinates. Then
there is an `L∞`-morphism over the identity from `T` to `T'` all of whose Taylor coefficients have
weight zero. Their coefficients are polynomials in the normal variables with smooth coefficients
(`GradedComplex.hasWeight_on_iff`). -/
theorem exists_weightZero_hom (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) :
    ∃ Φ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid, IsWeightZeroOn hU Φ := by
  obtain ⟨S, ⟨hS, h⟩, -⟩ := hT.existsUnique_extends zero
  obtain ⟨S', ⟨hS', h'⟩, -⟩ := hT'.existsUnique_extends zero
  obtain ⟨Φ, hΦ⟩ := GradedComplex.exists_weightZero_hom hS hS'
  obtain ⟨Φ', eΦ, -⟩ := existsUnique_homExtends hS hS' hT hT' h h' Φ
  exact ⟨Φ', hΦ.isWeightZeroOn eΦ⟩

/-- **Homotopies of weight zero over the smooth functions** (the first question of Remark 8.2, for
one tube). Let `U` be an open set of the tube that contains the zero section over `V`. Let `T` and
`T'` be homogeneous structures over the smooth functions on `U` on two finite homogeneous
resolutions of the same module of vector fields, for the same normal coordinates. Then any two
`L∞`-morphisms of weight zero from `T` to `T'` are homotopic by a homotopy of weight zero. -/
theorem weightZeroHomotopic_of_isWeightZeroOn (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U)
    {Φ₀ Φ₁ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid} (h₀ : IsWeightZeroOn hU Φ₀)
    (h₁ : IsWeightZeroOn hU Φ₁) : hT.WeightZeroHomotopic hT' Φ₀ Φ₁ := by
  have := β.finiteDimensional_of_finite
  obtain ⟨S, ⟨hS, h⟩, -⟩ := hT.existsUnique_extends zero
  obtain ⟨S', ⟨hS', h'⟩, -⟩ := hT'.existsUnique_extends zero
  obtain ⟨Ψ₀, hΨ₀, e₀⟩ := exists_homExtends_of_isWeightZeroOn zero h h' h₀
  obtain ⟨Ψ₁, hΨ₁, e₁⟩ := exists_homExtends_of_isWeightZeroOn zero h h' h₁
  exact weightZeroHomotopic_of_homExtends hS hS' hT hT' h h'
    (weightZeroHomotopic_of_isWeightZero hS hS' hΨ₀ hΨ₁) e₀ e₁

/-- **The space of comparison morphisms of weight zero over the smooth functions** (the first
question of Remark 8.2, for one tube). Let `U` contain the zero section over `V`. Let `T` and `T'`
be homogeneous structures over the smooth functions on `U` on two finite homogeneous resolutions of
the same module of vector fields, for the same normal coordinates. Then the space of the
`L∞`-morphisms of weight zero from `T` to `T'` is a contractible Kan complex. -/
theorem isContractibleKan_weightZeroMaps (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) :
    IsContractibleKan (hT.weightZeroMaps hT' : SSet.{0}) := by
  have := β.finiteDimensional_of_finite
  obtain ⟨S, ⟨hS, h⟩, -⟩ := hT.existsUnique_extends zero
  obtain ⟨S', ⟨hS', h'⟩, -⟩ := hT'.existsUnique_extends zero
  have hP := isWeightedFrame_polyFrame (V := V) (c := c) β
  obtain ⟨e⟩ := FreeComplex.nonempty_weightZeroMaps_iso (F := K.free) (G := K'.free)
    (toSmooth_injective hU zero) (smoothFrame_toSmooth β hU) hP.independent hP.comm
    (lie_smoothFrame β U) hS.isAlgebroid hS'.isAlgebroid hT.isAlgebroid hT'.isAlgebroid h h'
    hS.free_exact.d_mul_d hS'.free_exact.d_mul_d (K.free.compatible_weightPart K.weight)
    (K'.free.weightPart K'.weight ℝ)
  exact (GradedComplex.isContractibleKan_weightZeroMaps hS hS').of_iso e

/-- **Every comparison morphism over the smooth functions is homotopic to one of weight zero** (the
first question of Remark 8.2, for one tube). Let `U` contain the zero section over `V`. Let `T` and
`T'` be homogeneous structures over the smooth functions on `U` on two finite homogeneous
resolutions of the same module of vector fields, for the same normal coordinates. Then every
`L∞`-morphism from `T` to `T'`, of arbitrary weights, is homotopic to an `L∞`-morphism of weight
zero. -/
theorem exists_isWeightZeroOn_homotopic (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U)
    (Φ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid) :
    ∃ Φ₀ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid,
      IsWeightZeroOn hU Φ₀ ∧ hT.Homotopic hT' Φ Φ₀ := by
  have := β.finiteDimensional_of_finite
  obtain ⟨Φ₀, hΦ₀⟩ := hT.exists_weightZero_hom hT' zero
  exact ⟨Φ₀, hΦ₀, FreeComplex.homotopic_of_exact (F := K.freeOn hU) (F' := K'.freeOn hU)
    (D := smoothFrame β U ∘ e₀.symm) (D' := smoothFrame β U ∘ e₀'.symm) hT.isAlgebroid
    hT'.isAlgebroid (FreeComplex.baseChange_d_mul_d hT.free_exact.d_mul_d)
    (hT'.freeOn_exact hU)
    ((linearIndependent_smoothFrame β U).comp _ e₀'.symm.injective) Φ Φ₀⟩

/-- **Uniqueness of the homogeneous structure over the smooth functions up to homotopy** (the first
question of Remark 8.2, for one tube). Let `U` contain the zero section over `V`. Let `T` and `T'`
be homogeneous structures over the smooth functions on `U` on two finite homogeneous resolutions of
the same module of vector fields, for the same normal coordinates. Then there are `L∞`-morphisms `Φ`
from `T` to `T'` and `Ψ` from `T'` to `T` of weight zero whose two compositions are homotopic to the
identities by homotopies of weight zero. -/
theorem exists_weightZero_equivalence (hT : K.IsHomogeneousStructureOn hU β F e₀ T)
    (hT' : K'.IsHomogeneousStructureOn hU β F e₀' T') (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) :
    ∃ (Φ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid)
      (Ψ : LInfHom T'.toPreLInfAlgebroid T.toPreLInfAlgebroid),
      IsWeightZeroOn hU Φ ∧ IsWeightZeroOn hU Ψ ∧
        hT.WeightZeroHomotopic hT (Ψ.comp Φ) (LInfHom.id _) ∧
        hT'.WeightZeroHomotopic hT' (Φ.comp Ψ) (LInfHom.id _) := by
  obtain ⟨S, ⟨hS, h⟩, -⟩ := hT.existsUnique_extends zero
  obtain ⟨S', ⟨hS', h'⟩, -⟩ := hT'.existsUnique_extends zero
  have hj := (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem
  have hj' := (FreeComplex.isBaseChange_totalMap K'.free (toSmooth hU)).map_mem
  obtain ⟨Φ, Ψ, hΦ, hΨ, H, H'⟩ := GradedComplex.exists_weightZero_equivalence hS hS'
  obtain ⟨Φ', eΦ, -⟩ := existsUnique_homExtends hS hS' hT hT' h h' Φ
  obtain ⟨Ψ', eΨ, -⟩ := existsUnique_homExtends hS' hS hT' hT h' h Ψ
  exact ⟨Φ', Ψ', hΦ.isWeightZeroOn eΦ, hΨ.isWeightZeroOn eΨ,
    weightZeroHomotopic_of_homExtends hS hS hT hT h h H (comp_map_of_extends hj hj' eΦ eΨ)
      (id_map_of_extends hj),
    weightZeroHomotopic_of_homExtends hS' hS' hT' hT' h' h' H' (comp_map_of_extends hj' hj eΨ eΦ)
      (id_map_of_extends hj')⟩

end IsHomogeneousStructureOn

end GradedComplex

end Resolution
