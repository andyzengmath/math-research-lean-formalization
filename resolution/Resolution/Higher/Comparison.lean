module

public import Resolution.Analysis.Openness
public import Resolution.Higher.Main
public import Resolution.Higher.Mapping
public import Resolution.Higher.Slots

/-!
# Comparison of homogeneous structures on one tube

Let `F` be an involutive module of vector fields on a tube. A homogeneous structure on a finite
homogeneous resolution of `F` is a structure of an `L∞`-algebroid with the given differential and
anchor whose brackets have the normal weight zero (`GradedComplex.IsHomogeneousStructure`). It
exists by Proposition 8.1 of the paper. Remark 8.2 asks whether the comparison morphisms and the
homotopies between such structures can be chosen with weight zero. This file proves that they can,
if the two resolutions live on the same tube and the weights are defined by the same normal
coordinates, hence by the same Euler field.

* `GradedComplex.exists_weightZero_hom`: there is an `L∞`-morphism over the identity from each of
  the two structures to the other one, all of whose Taylor coefficients have weight zero.
* `GradedComplex.weightZeroHomotopic_of_isWeightZero`: any two morphisms of weight zero are
  homotopic with weight zero.
* `GradedComplex.exists_weightZero_equivalence`: so the homogeneous structure on a resolution of `F`
  is unique up to homotopy equivalences of weight zero.
* `GradedComplex.isContractibleKan_weightZeroMaps`: the space of all morphisms of weight zero is a
  contractible Kan complex.
* `GradedComplex.exists_isWeightZero_homotopic`: every `L∞`-morphism between the two structures, of
  arbitrary weights, is homotopic to one of weight zero.

The morphisms and the homotopies are defined over the polynomials in the normal variables with
smooth coefficients. Hence their Taylor coefficients are polynomials in the normal variables and
smooth in the parameters, and their values on frame elements are homogeneous of the degrees that are
given by the weights (`GradedComplex.IsWeightZero.degree_eq`). The resolutions are exact over the
smooth germs at the points of the zero section, and therefore at all points of the tube
(`GradedComplex.IsHomogeneousResolution.smoothExact`) and over the polynomials. The results follow
from a universal property with weights for complexes of free modules over a polynomial ring
(`FreeComplex.weightZero_universal`).

The parameter space is an open set `V` of a finite-dimensional vector space, that is, one chart, and
the terms of the resolutions are free modules with homogeneous frames. The comparison of structures
on different Euler tubes or for different normal coordinates is not treated.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TopologicalSpace
open scoped Matrix

namespace Resolution

/-! ### Complexes of free modules over a polynomial ring -/

namespace FreeComplex

/-- Let the anchor of an element be a derivation that raises the degrees of the polynomials by `e`.
Then the component of weight `e` of the element has the same anchor. -/
theorem anchor_decompose_eq {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {c : ℕ}
    {F : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}
    {D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}
    (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (hD : IsWeightedFrame (w 0) D) {e : ℤ}
    {x : F.Total} (hx : ∀ d, ∀ P ∈ polyPiece k S c d, F.anchor D x P ∈ polyPiece k S c (d + e)) :
    F.anchor D (decompose (F.weightPart w k) x e : F.Total) = F.anchor D x := by
  refine Derivation.ext fun P ↦ ?_
  induction P using Decomposition.inductionOn (polyPiece k S c) with
  | zero => rw [map_zero, map_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | @homogeneous d P =>
    rw [anchor_decompose_apply hF hD x e P.2, decompose_of_mem_same _ (hx d P P.2)]

/-- The identity of a structure on a complex with weights has weight zero. -/
private theorem hasWeight_id {k S : Type} [CommRing k] [Algebra ℚ k] [CommRing S] [Algebra k S]
    {c : ℕ} {F : FreeComplex (MvPolynomial (Fin c) S)} (w : ∀ i, Fin (F.rank i) → ℤ)
    (s : LInfAlgebroid (F.gradedModule k)) :
    HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0
      (LInfHom.id s.toPreLInfAlgebroid).F :=
  Resolution.hasWeight_id _ _

section Universal

variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {c : ℕ}
  {F : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}
  {D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}
  {s : LInfAlgebroid (F.gradedModule k)}
  (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (ex : F.Exact) (hD : IsWeightedFrame (w 0) D)
  (hs : F.IsAlgebroid D s)
  (hsw : HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0 s.q)
  {X : Type} [AddCommGroup X] [Module k X] [Module (MvPolynomial (Fin c) S) X]
  {𝓧 : DGModule (Cdga.ofComm k (MvPolynomial (Fin c) S)) X} {t : LInfAlgebroid 𝓧.toGrModule}
  {𝒰 : ℤ → Submodule k X} [Decomposition 𝒰]
  (h𝒰 : IsWeightedModule (polyPiece k S c) 𝓧.toGrModule 𝒰) (htw : HasWeight 𝓧.gr 𝒰 𝒰 0 t.q)
  (anchor : ∀ e, ∀ x ∈ 𝒰 e, ∀ d, ∀ P ∈ polyPiece k S c d, t.anchor x P ∈ polyPiece k S c (d + e))
  (range : ∀ x, t.anchor x ∈ LinearMap.range (F.anchor D))

include hF ex hD hsw h𝒰 htw anchor in
/-- The weights of an `L∞`-algebroid `t` of weight zero whose anchor takes values in the image of
the anchor of `s` are compatible with the weights of `s` over this image. -/
theorem isWeightedOver :
    IsWeightedOver (𝓦 := 𝓧) (𝓦' := F.dgModule k ex.d_mul_d) (polyPiece k S c) 𝒰 (F.weightPart w k)
      t s (t.anchor.codRestrict _ range) (F.anchor D).rangeRestrict where
  span := ofComm_gr_le_iSup_polyPiece
  source := h𝒰
  target := F.isWeightedModule_weightPart w
  source_q := htw
  target_q := hsw
  ker x hx e := by
    rw [rangeRestrict_anchor_eq_zero_iff hD.independent] at hx ⊢
    rw [matrix_mulVec_decompose hF, hx, decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
  lift e x hx := by
    obtain ⟨y, hy⟩ := range x
    refine ⟨_, SetLike.coe_mem (decompose (F.weightPart w k) y e), Subtype.ext ?_⟩
    exact (anchor_decompose_eq hF hD (hy ▸ anchor e x hx)).trans hy

variable [CharZero k] [IsScalarTower k (MvPolynomial (Fin c) S) X]
  [Module.Projective (MvPolynomial (Fin c) S) X]
  (neg : ∀ i, 0 ≤ i → 𝓧.gr i = ⊥) (ht : ∀ x, t.q (ι 𝓧.gr x) = 𝓧.d x)

include hF ex hD hs hsw h𝒰 htw anchor range neg ht in
/-- **Universality with weights.** Let `F` be an exact complex with homogeneous matrices over a
polynomial ring with coefficients in an algebra over a field of characteristic zero. Let `s` be a
structure of weight zero on `F` with the given differential, and let its anchor be given by
commuting linearly independent derivations that have the weights of the frame of `F₀`
(`IsWeightedFrame`). Let `t` be an `L∞`-algebroid on a graded projective module in negative degrees
that has weights, and let its unary bracket be the differential of this module. Let all brackets of
`t` have weight zero, let the anchor have weight zero, and let it take values in the image of the
anchor of `s`. Then there is an `L∞`-morphism of weight zero from `t` to `s`, any two such morphisms
are homotopic with weight zero, and the space of all such morphisms is a contractible Kan
complex. -/
theorem weightZero_universal :
    (∃ Φ : LInfHom t.toPreLInfAlgebroid s.toPreLInfAlgebroid,
      HasWeight 𝓧.gr 𝒰 (F.weightPart w k) 0 Φ.F) ∧
    (∀ Φ₀ Φ₁ : LInfHom t.toPreLInfAlgebroid s.toPreLInfAlgebroid,
      HasWeight 𝓧.gr 𝒰 (F.weightPart w k) 0 Φ₀.F → HasWeight 𝓧.gr 𝒰 (F.weightPart w k) 0 Φ₁.F →
      WeightZeroHomotopic (𝓦' := F.dgModule k ex.d_mul_d) 𝒰 (F.weightPart w k) ht hs.differential
        Φ₀ Φ₁) ∧
    IsContractibleKan (weightZeroMaps (𝓦' := F.dgModule k ex.d_mul_d) 𝒰 (F.weightPart w k) ht
      hs.differential h𝒰.compatible.symm : SSet.{0}) := by
  have hw := isWeightedOver hF ex hD hsw h𝒰 htw anchor range
  have closed := (hs.isResolution ex hD.independent).lie_mem
  obtain ⟨𝓑, h𝓑⟩ := exists_dualBasis_of_projective 𝓧.toGrModule (b := -1)
    fun i hi ↦ neg i (by lia)
  obtain ⟨𝓝, h𝓝⟩ := ex.exists_isAcyclicKernel k (F.anchor D).rangeRestrict
    (rangeRestrict_anchor_eq_zero_iff hD.independent)
  have h𝓐 := (Cdga.isFormAlgebra_ofComm k (MvPolynomial (Fin c) S)).isNonneg
  have hp := (t.toPreLInfAlgebroid.strictAnchor_of_neg neg).isStrictHom_anchor closed range
  have hp' := hs.isStrictHom _ closed (F.anchor D).mem_range_self
  have hp'' := LinearMap.surjective_rangeRestrict (F.anchor D)
  have hℓ := LInfAlgebroid.ofDerivations_q_ι _ closed
  have hinj := LInfAlgebroid.eq_zero_of_ofDerivations_Q _ closed
  refine ⟨?_, fun Φ₀ Φ₁ h₀ h₁ ↦ ?_, ?_⟩
  · obtain ⟨Φ, -, hΦ⟩ := hw.exists_hom ht hs.differential h𝓐 𝓑 ⟨-1, h𝓑⟩ hp hp' hp'' h𝓝
    exact ⟨Φ, hΦ⟩
  · exact hw.weightZeroHomotopic ht hs.differential h𝓐 𝓑 ⟨-1, h𝓑⟩ hℓ hinj hp hp' hp'' h𝓝 h₀ h₁
  · exact hw.isContractibleKan_weightZeroMaps ht hs.differential h𝓐 𝓑 ⟨-1, h𝓑⟩ hℓ hinj hp hp' hp''
      h𝓝

end Universal

/-- **Comparison of structures of weight zero.** Let `F` and `F'` be complexes with homogeneous
matrices over the same polynomial ring, with coefficients in an algebra over a field of
characteristic zero. Let the products of consecutive matrices of `F` be zero, and let `F'` be exact.
Let `s` and `s'` be structures of weight zero on `F` and on `F'` with the given differentials. On
each complex let the anchor be given by commuting linearly independent derivations that have the
weights of the frame of the term with index zero (`IsWeightedFrame`). Let the image of the anchor of
`s` lie in the image of the anchor of `s'`. Then there is an `L∞`-morphism of weight zero from `s`
to `s'`, any two such morphisms are homotopic with weight zero, and the space of all such morphisms
is a contractible Kan complex. -/
theorem weightZero_comparison {k S : Type} [Field k] [CharZero k] [CommRing S] [Algebra k S] {c : ℕ}
    {F F' : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}
    {w' : ∀ i, Fin (F'.rank i) → ℤ}
    {D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}
    {D' : Fin (F'.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}
    {s : LInfAlgebroid (F.gradedModule k)} {s' : LInfAlgebroid (F'.gradedModule k)}
    (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (hd : ∀ i, F.d i * F.d (i + 1) = 0)
    (hD : IsWeightedFrame (w 0) D) (hs : F.IsAlgebroid D s)
    (hsw : HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0 s.q)
    (hF' : ∀ i, Homogeneous (w' i) (w' (i + 1)) (F'.d i)) (ex' : F'.Exact)
    (hD' : IsWeightedFrame (w' 0) D') (hs' : F'.IsAlgebroid D' s')
    (hsw' : HasWeight (F'.gradedModule k).gr (F'.weightPart w' k) (F'.weightPart w' k) 0 s'.q)
    (range : ∀ x, F.anchor D x ∈ LinearMap.range (F'.anchor D')) :
    (∃ Φ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      HasWeight (F.gradedModule k).gr (F.weightPart w k) (F'.weightPart w' k) 0 Φ.F) ∧
    (∀ Φ₀ Φ₁ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      HasWeight (F.gradedModule k).gr (F.weightPart w k) (F'.weightPart w' k) 0 Φ₀.F →
      HasWeight (F.gradedModule k).gr (F.weightPart w k) (F'.weightPart w' k) 0 Φ₁.F →
      WeightZeroHomotopic (𝓦 := F.dgModule k hd) (𝓦' := F'.dgModule k ex'.d_mul_d)
        (F.weightPart w k) (F'.weightPart w' k) hs.differential hs'.differential Φ₀ Φ₁) ∧
    IsContractibleKan (weightZeroMaps (𝓦 := F.dgModule k hd) (𝓦' := F'.dgModule k ex'.d_mul_d)
      (F.weightPart w k) (F'.weightPart w' k) hs.differential hs'.differential
      (F.compatible_weightPart w).symm : SSet.{0}) :=
  weightZero_universal (𝓧 := F.dgModule k hd) hF' ex' hD' hs' hsw' (F.isWeightedModule_weightPart w)
    hsw (fun e x hx d P hP ↦ by
      have h := anchor_apply_mem hF hD hx hP
      rw [← hs.anchor] at h
      exact h)
    (fun x ↦ by
      have h := range x
      rw [← hs.anchor] at h
      exact h)
    (fun _ ↦ F.degreePart_eq_bot_of_nonneg k) hs.differential

/-- Let `R` be a commutative algebra over a field of characteristic zero. Let `s` and `s'` be
structures on two complexes over `R` with the given differentials and with anchors that are given by
frames of derivations. Let the products of consecutive matrices of the first complex be zero, let
the second complex be exact, and let its frame of derivations be linearly independent. Then any two
`L∞`-morphisms from `s` to `s'` are homotopic. -/
theorem homotopic_of_exact {k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    {F F' : FreeComplex R} {D : Fin (F.rank 0) → Derivation k R R}
    {D' : Fin (F'.rank 0) → Derivation k R R} {s : LInfAlgebroid (F.gradedModule k)}
    {s' : LInfAlgebroid (F'.gradedModule k)} (hs : F.IsAlgebroid D s) (hs' : F'.IsAlgebroid D' s')
    (hd : ∀ i, F.d i * F.d (i + 1) = 0) (ex' : F'.Exact) (indep : LinearIndependent R D')
    (Φ₀ Φ₁ : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    Homotopic (𝓦 := F.dgModule k hd) (𝓦' := F'.dgModule k ex'.d_mul_d) hs.differential
      hs'.differential Φ₀ Φ₁ := by
  let X : LInfAlgebroidCat (Cdga.ofComm k R) :=
    { carrier := F.Total
      dg := F.dgModule k hd
      str := s
      str_ι := hs.differential }
  have : Module.Projective R X.carrier := inferInstanceAs (Module.Projective R F.Total)
  have h := (hs'.isResolution ex' indep).isContractibleKan_mapSSet (X := X)
    (fun _ ↦ F.degreePart_eq_bot_of_nonneg k) fun x ↦ by
      refine ⟨Φ₀.F (ι _ x), Derivation.ext fun f ↦ ?_⟩
      have h := Φ₀.map_Q f (ι _ x)
      rw [expo_ι Φ₀.isHomog_F Φ₀.F_one, hs'.Q_ι, ← s.anchor_apply] at h
      exact h.symm
  exact nonempty_edge_of_isContractibleKan h _ _

end FreeComplex

/-! ### Images of the anchors -/

section Anchor

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ} {F F' : FreeComplex R}
  {D : Fin n → Derivation k R R}

/-- If the image of the first matrix of one complex lies in the image of the first matrix of
another complex, for numberings of the frames by the same derivations, then the same holds for the
images of the anchors. -/
private theorem anchor_mem_range (e₀ : Fin n ≃ Fin (F.rank 0)) (e₀' : Fin n ≃ Fin (F'.rank 0))
    (le : LinearMap.range ((F.d 0).submatrix e₀ id).mulVecLin ≤
      LinearMap.range ((F'.d 0).submatrix e₀' id).mulVecLin) (x : F.Total) :
    F.anchor (D ∘ e₀.symm) x ∈ LinearMap.range (F'.anchor (D ∘ e₀'.symm)) := by
  obtain ⟨y, hy⟩ := le ⟨x 0, rfl⟩
  refine ⟨Pi.single 0 y, ?_⟩
  rw [FreeComplex.anchor_comp_symm, FreeComplex.anchor_comp_symm, Pi.single_eq_same]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (· • D a) (congrFun hy a)

end Anchor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e m n n' : ℕ}

/-- If the smooth image of a matrix lies in the smooth image of a homogeneous matrix at the points
of the zero section, then the same holds for the images over the polynomials with smooth
coefficients. -/
theorem range_mulVecLin_le_of_imageAt_le [FiniteDimensional ℝ E] {w₀ : Fin m → ℤ} {w₁ : Fin n' → ℤ}
    {A : Matrix (Fin m) (Fin n) (Poly V c)} {A' : Matrix (Fin m) (Fin n') (Poly V c)}
    (hA' : Homogeneous w₀ w₁ A') (le : ∀ s : V, imageAt A s 0 ≤ imageAt A' s 0) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range A'.mulVecLin := by
  rintro _ ⟨t, rfl⟩
  exact mem_range_of_toGerm hA' fun s ↦ le s
    ⟨fun b ↦ toGerm s 0 (t b), (funext fun a ↦ RingHom.map_mulVec (toGerm s 0) A t a).symm⟩

/-! ### Homogeneous structures on the resolutions of a module of vector fields -/

namespace GradedComplex

/-- The elements of a graded complex in the terms `F₁, F₂, …` are graded by the weights. -/
instance (K : GradedComplex V c) : Decomposition (K.free.weightPart K.weight ℝ) :=
  (K.free.isInternal_weightPart K.weight).chooseDecomposition

/-- **Homogeneous resolutions of a module of vector fields.** Let `F` be a module of vector fields
on the tube over `V`. Let `K` be a finite complex of graded free modules over the polynomials in the
normal variables with smooth coefficients. Let the bijection `e₀` identify the constant frame of the
vector fields, which is given by the basis `β` of `E` and the normal coordinates, with the frame of
the term `F₀` of `K`. Then the terms `F₁, F₂, …` of `K` are a homogeneous resolution of `F` at the
points of the zero section if the following conditions hold. They imply that `K` is exact over the
smooth germs at all points of the tube (`IsHomogeneousResolution.smoothExact`). -/
structure IsHomogeneousResolution (β : Module.Basis (Fin e) ℝ E) (F : FieldModule E c)
    (K : GradedComplex V c) (e₀ : Fin (e + c) ≃ Fin (K.rank 0)) : Prop where
  /-- The constant frame has its weights: `0` for the tangential fields and `-1` for the normal
  ones. -/
  weight : ∀ a, K.weight 0 (e₀ a) = frameWeight e c a
  /-- At the points of the zero section `F` is the image of the first matrix over the smooth
  germs. -/
  generates : ∀ s : V, F ((s : E), 0) =
    (imageAt ((K.d 0).submatrix e₀ id) s 0).map (fieldOf β ((s : E), 0))
  /-- At these points `K` is exact over the smooth germs. -/
  exact : ∀ s : V, K.SmoothExact s 0

/-- **Homogeneous structures on the resolutions of a module of vector fields.** The structure `S` of
an `L∞`-algebroid on the terms of a homogeneous resolution `K` of `F`, over the polynomials in the
normal variables with smooth coefficients, is homogeneous if it has the given differential and
anchor and if all its brackets have weight zero. -/
structure IsHomogeneousStructure (β : Module.Basis (Fin e) ℝ E) (F : FieldModule E c)
    (K : GradedComplex V c) (e₀ : Fin (e + c) ≃ Fin (K.rank 0))
    (S : LInfAlgebroid (K.free.gradedModule ℝ)) : Prop
    extends K.IsHomogeneousResolution β F e₀ where
  /-- The unary bracket of `S` is the differential, and the anchor is given by the first matrix. -/
  isAlgebroid : K.free.IsAlgebroid (polyFrame V c β ∘ e₀.symm) S
  /-- All brackets of `S` have weight zero. -/
  hasWeight : HasWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ)
    (K.free.weightPart K.weight ℝ) 0 S.q

/-- An `L∞`-morphism between structures on two graded complexes has weight zero if all its Taylor
coefficients have weight zero: the value on elements of the weights `D₁, …, Dₙ` has the weight
`D₁ + ⋯ + Dₙ`. -/
def IsWeightZero {K K' : GradedComplex V c} {S : LInfAlgebroid (K.free.gradedModule ℝ)}
    {S' : LInfAlgebroid (K'.free.gradedModule ℝ)}
    (Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid) : Prop :=
  HasWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ)
    (K'.free.weightPart K'.weight ℝ) 0 Φ.F

variable {β : Module.Basis (Fin e) ℝ E} {F : FieldModule E c} {K K' : GradedComplex V c}
  {e₀ : Fin (e + c) ≃ Fin (K.rank 0)} {e₀' : Fin (e + c) ≃ Fin (K'.rank 0)}
  {S : LInfAlgebroid (K.free.gradedModule ℝ)} {S' : LInfAlgebroid (K'.free.gradedModule ℝ)}

namespace IsHomogeneousResolution

/-- A homogeneous resolution is exact over the smooth germs at all points of the tube. -/
theorem smoothExact (hS : K.IsHomogeneousResolution β F e₀) (s : V) (y : Coord c) :
    K.SmoothExact s y :=
  have := β.finiteDimensional_of_finite
  smoothExact_of_zero (hS.exact s) y

/-- A homogeneous resolution is exact over the polynomials with smooth coefficients. -/
theorem free_exact (hS : K.IsHomogeneousResolution β F e₀) : K.free.Exact :=
  have := β.finiteDimensional_of_finite
  K.exact_of_smoothExact hS.exact

/-- The frame of derivations, in the numbering of the frame of the complex, has the weights of this
frame. -/
theorem isWeightedFrame (hS : K.IsHomogeneousResolution β F e₀) :
    IsWeightedFrame (K.weight 0) (polyFrame V c β ∘ e₀.symm) :=
  (isWeightedFrame_polyFrame β).comp_symm e₀ hS.weight

/-- The anchors of two homogeneous resolutions of the same module have the same image over the
polynomials with smooth coefficients. -/
theorem anchor_mem (hS : K.IsHomogeneousResolution β F e₀)
    (hS' : K'.IsHomogeneousResolution β F e₀') (x : K.free.Total) :
    K.free.anchor (polyFrame V c β ∘ e₀.symm) x ∈
      LinearMap.range (K'.free.anchor (polyFrame V c β ∘ e₀'.symm)) := by
  have := β.finiteDimensional_of_finite
  have hA : Homogeneous (frameWeight e c) (K'.weight 1) ((K'.d 0).submatrix e₀' id) :=
    fun a b l h ↦ hS'.weight a ▸ K'.homogeneous 0 (e₀' a) b l h
  refine anchor_mem_range (F := K.free) (F' := K'.free) e₀ e₀'
    (range_mulVecLin_le_of_imageAt_le hA fun s ↦ le_of_eq ?_) x
  exact Submodule.map_injective_of_injective (fieldOf_injective β _)
    ((hS.generates s).symm.trans (hS'.generates s))

end IsHomogeneousResolution

namespace IsHomogeneousStructure

/-- **Homotopies of weight zero** between `L∞`-morphisms `Φ₀` and `Φ₁` of homogeneous structures.
There is an `L∞`-morphism between the scalar extensions of the two structures to the polynomial
forms on the interval all of whose Taylor coefficients have weight zero, where the coordinate `t` of
the interval and its differential have the weight zero, and whose restrictions to the endpoints
of the interval are `Φ₀` and `Φ₁` (`WeightZeroHomotopic`). -/
def WeightZeroHomotopic (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S')
    (Φ₀ Φ₁ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid) : Prop :=
  Resolution.WeightZeroHomotopic (𝓦 := K.free.dgModule ℝ hS.free_exact.d_mul_d)
    (𝓦' := K'.free.dgModule ℝ hS'.free_exact.d_mul_d) (K.free.weightPart K.weight ℝ)
    (K'.free.weightPart K'.weight ℝ) hS.isAlgebroid.differential hS'.isAlgebroid.differential Φ₀ Φ₁

/-- **Homotopies** between `L∞`-morphisms `Φ₀` and `Φ₁` of homogeneous structures, of arbitrary
weights: the edges in the space of all `L∞`-morphisms (`Homotopic`). -/
def Homotopic (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S')
    (Φ₀ Φ₁ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid) : Prop :=
  Resolution.Homotopic (𝓦 := K.free.dgModule ℝ hS.free_exact.d_mul_d)
    (𝓦' := K'.free.dgModule ℝ hS'.free_exact.d_mul_d) hS.isAlgebroid.differential
    hS'.isAlgebroid.differential Φ₀ Φ₁

/-- **The space of morphisms of weight zero** between two homogeneous structures. Its `n`-simplices
are the `L∞`-morphisms between the scalar extensions of the two structures to the polynomial forms
on the `n`-simplex all of whose Taylor coefficients have weight zero, where the forms have the
weight zero. It is a simplicial subset of the space of all `L∞`-morphisms, and its edges are the
homotopies of weight zero (`weightZeroHomotopic_iff_nonempty_edge`). -/
def weightZeroMaps (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S') :
    (mapSSet (𝓦 := K.free.dgModule ℝ hS.free_exact.d_mul_d)
      (𝓦' := K'.free.dgModule ℝ hS'.free_exact.d_mul_d) hS.isAlgebroid.differential
      hS'.isAlgebroid.differential).Subcomplex :=
  Resolution.weightZeroMaps (K.free.weightPart K.weight ℝ) (K'.free.weightPart K'.weight ℝ) _ _
    (K.free.compatible_weightPart K.weight).symm

end IsHomogeneousStructure

/-- **Existence of homogeneous structures** (Proposition 8.1). Let `F` be a module of vector fields
that is closed under the Lie bracket at the points of the zero section, and let `K` be a homogeneous
resolution of `F`. Then there is a homogeneous structure on `K`. -/
theorem IsHomogeneousResolution.exists_isHomogeneousStructure
    (hK : K.IsHomogeneousResolution β F e₀) (inv : ∀ s : V, InvolutiveAt F ((s : E), 0)) :
    ∃ S : LInfAlgebroid (K.free.gradedModule ℝ), K.IsHomogeneousStructure β F e₀ S := by
  obtain ⟨S, hS, hw, -⟩ := K.exists_homogeneous_structure β e₀ hK.weight hK.exact fun s ↦ by
    have h := hK.generates s
    rw [← generated_columnField] at h
    simpa only [InvolutiveAt, h] using inv s
  exact ⟨S, hK, hS, hw⟩

/-- The comparison theorem for two free complexes, for homogeneous structures on two resolutions of
the same module. -/
private theorem comparison (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S') :
    (∃ Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid, IsWeightZero Φ) ∧
    (∀ Φ₀ Φ₁ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid,
      IsWeightZero Φ₀ → IsWeightZero Φ₁ → hS.WeightZeroHomotopic hS' Φ₀ Φ₁) ∧
    IsContractibleKan (hS.weightZeroMaps hS' : SSet.{0}) :=
  FreeComplex.weightZero_comparison (F := K.free) (F' := K'.free) (w := K.weight) (w' := K'.weight)
    K.homogeneous hS.free_exact.d_mul_d hS.isWeightedFrame hS.isAlgebroid hS.hasWeight
    K'.homogeneous hS'.free_exact hS'.isWeightedFrame hS'.isAlgebroid hS'.hasWeight
    (hS.anchor_mem hS'.toIsHomogeneousResolution)

/-- **Comparison morphisms of weight zero** (the first question of Remark 8.2, for one tube). Let
`S` and `S'` be homogeneous structures on two finite homogeneous resolutions of the same module of
vector fields on the same tube, with the same normal coordinates. Then there is an `L∞`-morphism
over the identity from `S` to `S'` all of whose Taylor coefficients have weight zero. They are
multilinear over the polynomials in the normal variables with smooth coefficients. -/
theorem exists_weightZero_hom (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S') :
    ∃ Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid, IsWeightZero Φ :=
  (comparison hS hS').1

/-- **Homotopies of weight zero** (the first question of Remark 8.2, for one tube). Let `S` and `S'`
be homogeneous structures on two finite homogeneous resolutions of the same module of vector fields
on the same tube, with the same normal coordinates. Then any two `L∞`-morphisms of weight zero from
`S` to `S'` are homotopic by a homotopy of weight zero. -/
theorem weightZeroHomotopic_of_isWeightZero (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S')
    {Φ₀ Φ₁ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid} (h₀ : IsWeightZero Φ₀)
    (h₁ : IsWeightZero Φ₁) : hS.WeightZeroHomotopic hS' Φ₀ Φ₁ :=
  (comparison hS hS').2.1 Φ₀ Φ₁ h₀ h₁

/-- **The space of comparison morphisms of weight zero** (the first question of Remark 8.2, for one
tube). Let `S` and `S'` be homogeneous structures on two finite homogeneous resolutions of the same
module of vector fields on the same tube, with the same normal coordinates. Then the space of the
`L∞`-morphisms of weight zero from `S` to `S'` is a contractible Kan complex. -/
theorem isContractibleKan_weightZeroMaps (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S') :
    IsContractibleKan (hS.weightZeroMaps hS' : SSet.{0}) :=
  (comparison hS hS').2.2

/-- **Every comparison morphism is homotopic to one of weight zero** (the first question of
Remark 8.2, for one tube). Let `S` and `S'` be homogeneous structures on two finite homogeneous
resolutions of the same module of vector fields on the same tube, with the same normal coordinates.
Then every `L∞`-morphism from `S` to `S'`, of arbitrary weights, is homotopic to an `L∞`-morphism of
weight zero. -/
theorem exists_isWeightZero_homotopic (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S')
    (Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid) :
    ∃ Φ₀ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid,
      IsWeightZero Φ₀ ∧ hS.Homotopic hS' Φ Φ₀ := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_weightZero_hom hS hS'
  exact ⟨Φ₀, hΦ₀, FreeComplex.homotopic_of_exact (F := K.free) (F' := K'.free) hS.isAlgebroid
    hS'.isAlgebroid hS.free_exact.d_mul_d hS'.free_exact hS'.isWeightedFrame.independent Φ Φ₀⟩

/-- The composition of `L∞`-morphisms of weight zero has weight zero. -/
theorem IsWeightZero.comp {K'' : GradedComplex V c} {S'' : LInfAlgebroid (K''.free.gradedModule ℝ)}
    {Ψ : LInfHom S'.toPreLInfAlgebroid S''.toPreLInfAlgebroid}
    {Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid} (hΨ : IsWeightZero Ψ)
    (hΦ : IsWeightZero Φ) : IsWeightZero (Ψ.comp Φ) :=
  HasWeight.comp_hom (K'.free.compatible_weightPart K'.weight) hΨ hΦ

/-- The identity has weight zero. -/
theorem isWeightZero_id (S : LInfAlgebroid (K.free.gradedModule ℝ)) :
    IsWeightZero (LInfHom.id S.toPreLInfAlgebroid) :=
  FreeComplex.hasWeight_id (F := K.free) K.weight S

/-- **Uniqueness of the homogeneous structure up to homotopy** (the first question of Remark 8.2,
for one tube). Let `S` and `S'` be homogeneous structures on two finite homogeneous resolutions of
the same module of vector fields on the same tube, with the same normal coordinates. Then there are
`L∞`-morphisms `Φ` from `S` to `S'` and `Ψ` from `S'` to `S` of weight zero whose two compositions
are homotopic to the identities by homotopies of weight zero. -/
theorem exists_weightZero_equivalence (hS : K.IsHomogeneousStructure β F e₀ S)
    (hS' : K'.IsHomogeneousStructure β F e₀' S') :
    ∃ (Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid)
      (Ψ : LInfHom S'.toPreLInfAlgebroid S.toPreLInfAlgebroid),
      IsWeightZero Φ ∧ IsWeightZero Ψ ∧ hS.WeightZeroHomotopic hS (Ψ.comp Φ) (LInfHom.id _) ∧
        hS'.WeightZeroHomotopic hS' (Φ.comp Ψ) (LInfHom.id _) := by
  obtain ⟨Φ, hΦ⟩ := exists_weightZero_hom hS hS'
  obtain ⟨Ψ, hΨ⟩ := exists_weightZero_hom hS' hS
  exact ⟨Φ, Ψ, hΦ, hΨ, weightZeroHomotopic_of_isWeightZero hS hS (hΨ.comp hΦ) (isWeightZero_id S),
    weightZeroHomotopic_of_isWeightZero hS' hS' (hΦ.comp hΨ) (isWeightZero_id S')⟩

/-- The Taylor coefficients of an `L∞`-morphism of weight zero on frame elements are homogeneous
polynomials in the normal variables with smooth coefficients. The coefficient of a frame element of
weight `w'` in the value on frame elements of the weights `w₁, …, wₙ` has the degree
`w₁ + ⋯ + wₙ - w'`, and it vanishes if this number is negative. -/
theorem IsWeightZero.degree_eq {Φ : LInfHom S.toPreLInfAlgebroid S'.toPreLInfAlgebroid}
    (hΦ : IsWeightZero Φ) {n : ℕ} (x : Fin n → Σ i, Fin (K.rank (i + 1))) (i : ℕ)
    (b : Fin (K'.rank (i + 1))) {l : Fin c →₀ ℕ}
    (hl : (nary (K.free.gradedModule ℝ).gr Φ.F (fun j ↦ K.free.frameElement (x j)) i b).coeff l ≠
      0) : (l.degree : ℤ) = ∑ j, K.weight ((x j).1 + 1) (x j).2 - K'.weight (i + 1) b := by
  have h := FreeComplex.degree_eq_of_hasWeight (F := K.free) (F' := K'.free) (w := K.weight)
    (w' := K'.weight) hΦ x i b hl
  rwa [zero_add] at h

end GradedComplex

end Resolution
