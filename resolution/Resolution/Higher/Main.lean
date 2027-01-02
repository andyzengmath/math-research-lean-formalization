module

public import Resolution.Higher.Gluing
public import Resolution.Higher.Strict
public import Resolution.Higher.Universal

/-!
# Homogeneous higher structures on homogeneous resolutions

Let `0 ← F ← F₁ ← F₂ ← ⋯` be a finite resolution of an involutive module `F` of vector fields on a
tube by free modules whose frames have integral weights and whose matrices are homogeneous.

* `GradedComplex.exists_homogeneous_structure` (Proposition 8.1 of the paper): the resolution has
  the structure of an `L∞`-algebroid with the given differential and anchor such that all brackets
  have the normal weight zero. The brackets of the frame elements are polynomials in the normal
  variables with smooth coefficients, and they determine the brackets of smooth sections.
* `GradedComplex.StartsWith.exists_homogeneous_structure` (Corollary 6.11): this holds for every
  resolution that starts with a given homogeneous matrix for `F`.
* `GradedComplex.universal_structure` (Proposition 8.1): over the smooth functions the resolution
  with this structure is a geometric resolution of `F` in the sense of the library `HolFol`, and it
  is universal among the `L∞`-algebroids whose anchor takes values in `F`.
* `GradedComplex.exists_strictDGLieAlgebroid` (Corollary 8.3): if the frame of `Fᵢ₊₁` has the weight
  `i`, then the structure is a strict dg Lie algebroid.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TopologicalSpace
open scoped Matrix

namespace Resolution

section Numbering

variable {k R S : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {c m n : ℕ}

/-- A weighted frame of derivations remains one if it is numbered in another way. -/
theorem IsWeightedFrame.comp_symm {w : Fin n → ℤ} {w' : Fin m → ℤ}
    {D : Fin n → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}
    (hD : IsWeightedFrame w D) (e₀ : Fin n ≃ Fin m) (weight : ∀ a, w' (e₀ a) = w a) :
    IsWeightedFrame w' (D ∘ e₀.symm) where
  comm _ _ := hD.comm _ _
  independent := hD.independent.comp _ e₀.symm.injective
  mem a _ _ hP := by
    have h := hD.mem (e₀.symm a) hP
    rwa [← weight, e₀.apply_symm_apply] at h

variable {F : FreeComplex R} {D : Fin n → Derivation k R R}

/-- For a frame that is numbered by `e₀`, the coefficients of the anchor are given by the first
matrix with its rows in the same numbering. -/
theorem FreeComplex.anchor_comp_symm (e₀ : Fin n ≃ Fin (F.rank 0)) (x : F.Total) :
    F.anchor (D ∘ e₀.symm) x = ∑ a, ((F.d 0).submatrix e₀ id *ᵥ x 0) a • D a := by
  rw [FreeComplex.anchor_apply]
  refine (Fintype.sum_equiv e₀ _ _ fun a ↦ ?_).symm
  rw [Function.comp_apply, e₀.symm_apply_apply]
  rfl

/-- The image of the anchor is closed under the commutator if the image of the first matrix is
closed under the bracket of coefficients. -/
private theorem main_lie_mem_range (comm : ∀ a b, ⁅D a, D b⁆ = 0) (e₀ : Fin n ≃ Fin (F.rank 0))
    (closed : ∀ u ∈ LinearMap.range ((F.d 0).submatrix e₀ id).mulVecLin,
      ∀ v ∈ LinearMap.range ((F.d 0).submatrix e₀ id).mulVecLin,
        frameBracket D u v ∈ LinearMap.range ((F.d 0).submatrix e₀ id).mulVecLin) :
    ∀ X ∈ LinearMap.range (F.anchor (D ∘ e₀.symm)),
      ∀ Y ∈ LinearMap.range (F.anchor (D ∘ e₀.symm)),
        ⁅X, Y⁆ ∈ LinearMap.range (F.anchor (D ∘ e₀.symm)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := closed _ ⟨x 0, rfl⟩ _ ⟨z 0, rfl⟩
  refine ⟨Pi.single 0 y, ?_⟩
  rw [FreeComplex.anchor_comp_symm, FreeComplex.anchor_comp_symm, FreeComplex.anchor_comp_symm,
    lie_sum_smul comm, Pi.single_eq_same]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (· • D a) (congrFun hy a)

end Numbering

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e : ℕ}

namespace GradedComplex

/-- The complex of free modules over the polynomials with smooth coefficients that underlies a
graded complex. -/
def free (K : GradedComplex V c) : FreeComplex (Poly V c) where
  rank := K.rank
  d := K.d
  length := K.length
  rank_eq_zero := K.rank_eq_zero

/-- The complex of free modules over the smooth functions on an open set of the tube that is defined
by a graded complex. -/
abbrev freeOn (K : GradedComplex V c) {U : Opens (E × Coord c)} (hU : ∀ x ∈ U, x.1 ∈ V) :
    FreeComplex (smoothOn U) :=
  K.free.baseChange (toSmooth hU)

/-- **Homogeneous higher structures** (Proposition 8.1, existence). Let `K` be a finite complex of
graded free modules whose target is the module of vector fields on the tube over `V`. The basis `β`
of `E` and the normal coordinates give the constant frame of these fields, with the weights `0` and
`-1`, and the bijection `e₀` identifies it with the frame of `F₀`. At the points of the zero section
let `K` be exact on smooth germs, and let the fields of the columns of the first matrix generate a
module that is closed under the Lie bracket. Then:

* Over the polynomials in the normal variables with smooth coefficients, the sum of the terms
  `F₁, F₂, …` has a structure `S` of an `L∞`-algebroid. Its unary bracket is the differential, its
  anchor is given by the first matrix, it has no higher anchors, and all its brackets have the
  weight zero. The anchor has the weight zero because the first matrix is homogeneous. By
  `FreeComplex.homogeneous_nary`, the coefficients of a bracket of frame elements are homogeneous
  polynomials, whose degree is given by the weights.
* Over the smooth functions on an open set `U` of the tube, the complex with the same matrices has
  exactly one structure with the given differential and anchor that extends `S`: the map from the
  polynomials to the smooth functions commutes with all brackets and with the anchors. -/
theorem exists_homogeneous_structure (β : Module.Basis (Fin e) ℝ E) (K : GradedComplex V c)
    (e₀ : Fin (e + c) ≃ Fin (K.rank 0))
    (weight : ∀ a, K.weight 0 (e₀ a) = frameWeight e c a) (ex : ∀ s : V, K.SmoothExact s 0)
    (inv : ∀ s : V, InvolutiveAt (generated (columnField β ((K.d 0).submatrix e₀ id)))
      ((s : E), 0)) :
    ∃ S : LInfAlgebroid (K.free.gradedModule ℝ),
      K.free.IsAlgebroid (polyFrame V c β ∘ e₀.symm) S ∧
        HasWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ)
          (K.free.weightPart K.weight ℝ) 0 S.q ∧
        ∀ (U : Opens (E × Coord c)) (hU : ∀ x ∈ U, x.1 ∈ V),
          ∃! S' : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ),
            (K.freeOn hU).IsAlgebroid (smoothFrame β U ∘ e₀.symm) S' ∧
              K.free.Extends (toSmooth hU) S S' := by
  have := β.finiteDimensional_of_finite
  have hP : IsWeightedFrame (frameWeight e c) (polyFrame V c β) := isWeightedFrame_polyFrame β
  have hD := hP.comp_symm e₀ weight
  have hA : Homogeneous (frameWeight e c) (K.weight 1) ((K.d 0).submatrix e₀ id) :=
    fun a b l h ↦ weight a ▸ K.homogeneous 0 (e₀ a) b l h
  have closed := main_lie_mem_range (F := K.free) hP.comm e₀
    fun _ hu _ hv ↦ frameBracket_mem_range β hA inv hu hv
  obtain ⟨S, hS, hw⟩ := FreeComplex.exists_isAlgebroid (F := K.free) (w := K.weight) K.homogeneous
    (K.exact_of_smoothExact ex) hD closed
  exact ⟨S, hS, hw, fun U hU ↦ hS.existsUnique_baseChange
    (fun a ↦ smoothFrame_toSmooth β hU (e₀.symm a)) hD.independent hD.comm
    fun _ _ ↦ lie_smoothFrame β U _ _⟩

/-- **Higher structures on the resolutions of an involutive module** (Corollary 6.11, second part).
At the points of the zero section let the module `F` of vector fields be the smooth image of the
matrix `A`, and let it be closed under the Lie bracket. Let `K` be a graded complex that starts with
`A` and is exact on smooth germs at these points, such as the complexes in `euler_realization`. Then
`K` has the structures of `GradedComplex.exists_homogeneous_structure`, with the anchor given by
`A`. -/
theorem StartsWith.exists_homogeneous_structure (β : Module.Basis (Fin e) ℝ E)
    {F : FieldModule E c} {n : ℕ} {w₁ : Fin n → ℤ} {A : Matrix (Fin (e + c)) (Fin n) (Poly V c)}
    {K : GradedComplex V c} (st : K.StartsWith (frameWeight e c) w₁ A)
    (gen : ∀ s : V, F ((s : E), 0) = (imageAt A s 0).map (fieldOf β ((s : E), 0)))
    (inv : ∀ s : V, InvolutiveAt F ((s : E), 0)) (ex : ∀ s : V, K.SmoothExact s 0) :
    ∃ (e₀ : Fin (e + c) ≃ Fin (K.rank 0)) (e₁ : Fin n ≃ Fin (K.rank 1)),
      (∀ a b, K.d 0 (e₀ a) (e₁ b) = A a b) ∧ ∃ S : LInfAlgebroid (K.free.gradedModule ℝ),
        K.free.IsAlgebroid (polyFrame V c β ∘ e₀.symm) S ∧
          HasWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ)
            (K.free.weightPart K.weight ℝ) 0 S.q ∧
          ∀ (U : Opens (E × Coord c)) (hU : ∀ x ∈ U, x.1 ∈ V),
            ∃! S' : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ),
              (K.freeOn hU).IsAlgebroid (smoothFrame β U ∘ e₀.symm) S' ∧
                K.free.Extends (toSmooth hU) S S' := by
  obtain ⟨e₀, e₁, weight, -, entry⟩ := st
  refine ⟨e₀, e₁, entry, K.exists_homogeneous_structure β e₀ weight ex fun s ↦ ?_⟩
  obtain rfl : A = (K.d 0).submatrix e₀ e₁ := Matrix.ext fun a b ↦ (entry a b).symm
  have same : imageAt ((K.d 0).submatrix e₀ e₁) s 0 = imageAt ((K.d 0).submatrix e₀ id) s 0 := by
    rw [imageAt, imageAt, Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact congrArg _ (e₁.surjective.range_comp (((K.d 0).submatrix e₀ id).map (toGerm s 0)).col)
  have h := gen s
  rw [same, ← generated_columnField] at h
  simpa only [InvolutiveAt, h] using inv s

/-- **Universality** (Proposition 8.1). Let `K` be exact on smooth germs at the points of an open
set `U` of the tube. Let `S'` be an `L∞`-algebroid on the complex over the smooth functions on `U`
with the given differential and anchor, such as the extension in `exists_homogeneous_structure`. Let
`L` be the image of the anchor, a module of derivations of the smooth functions on `U`. Then:

* The complex over the smooth functions on `U` is exact, and with `S'` it is a geometric resolution
  of `L`: an `L∞`-algebroid on graded projective modules in negative degrees for which the complex
  with the anchor as augmentation is exact.
* Let `X` be an `L∞`-algebroid over the smooth functions on `U` on graded projective modules in
  negative degrees, of any rank and of any length, whose anchor takes values in `L`. Then there is
  an `L∞`-morphism from `X` to `S'`. The simplicial set of these morphisms, whose `n`-simplices have
  coefficients in the polynomial forms on the `n`-simplex, is a contractible Kan complex. Its
  vertices are the `L∞`-morphisms from `X` to `S'`, so any two of these are homotopic. -/
theorem universal_structure (β : Module.Basis (Fin e) ℝ E) (K : GradedComplex V c)
    (e₀ : Fin (e + c) ≃ Fin (K.rank 0)) {U : Opens (E × Coord c)}
    (hU : ∀ x ∈ U, x.1 ∈ V) (ex : ∀ x : U, K.SmoothExact ⟨x.1.1, hU x x.2⟩ x.1.2)
    {S' : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ)}
    (hS' : (K.freeOn hU).IsAlgebroid (smoothFrame β U ∘ e₀.symm) S') :
    ∃ exact : (K.freeOn hU).Exact,
      (hS'.toCat exact).IsResolution
          (LinearMap.range ((K.freeOn hU).anchor (smoothFrame β U ∘ e₀.symm))) ∧
        ∀ (X : LInfAlgebroidCat (Cdga.ofComm ℝ (smoothOn U)))
          [Module.Projective (smoothOn U) X.carrier], (∀ i, 0 ≤ i → X.dg.gr i = ⊥) →
          (∀ x, X.str.anchor x ∈
            LinearMap.range ((K.freeOn hU).anchor (smoothFrame β U ∘ e₀.symm))) →
          Nonempty (LInfHom X.str.toPreLInfAlgebroid S'.toPreLInfAlgebroid) ∧
            IsContractibleKan (mapSSet X.str_ι hS'.differential
              (𝓦' := (K.freeOn hU).dgModule ℝ exact.d_mul_d)) := by
  have := β.finiteDimensional_of_finite
  have exact : (K.freeOn hU).Exact := K.exact_toSmooth hU ex
  have h := hS'.isResolution exact ((linearIndependent_smoothFrame β U).comp _ e₀.symm.injective)
  exact ⟨exact, h, fun X _ neg hX ↦ ⟨h.nonempty_hom neg hX, h.isContractibleKan_mapSSet neg hX⟩⟩

/-- **Linear weights** (Corollary 8.3). Let the frame of `Fᵢ₊₁` have the weight `i`, and let `S` be
a structure of weight zero on `K`. Then all brackets of `S` with at least three inputs vanish, and
after the shift by one, which places `F₁` in degree zero, `S` is a strict dg Lie algebroid; the
signs are given in `FreeComplex.IsShifted`. The same holds for every structure over the smooth
functions on an open set of the tube that extends `S`. The complex `K` need not be exact. -/
theorem exists_strictDGLieAlgebroid (β : Module.Basis (Fin e) ℝ E) (K : GradedComplex V c)
    (e₀ : Fin (e + c) ≃ Fin (K.rank 0)) (linear : ∀ i b, K.weight (i + 1) b = i)
    {S : LInfAlgebroid (K.free.gradedModule ℝ)}
    (hS : K.free.IsAlgebroid (polyFrame V c β ∘ e₀.symm) S)
    (hw : HasWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ)
      (K.free.weightPart K.weight ℝ) 0 S.q) :
    ((∀ n, 3 ≤ n → ∀ x ∈ ar (K.free.gradedModule ℝ).gr n, S.q x = 0) ∧
      ∃! G : StrictDGLieAlgebroid ℝ (Poly V c) K.free.Total,
        K.free.IsShifted (polyFrame V c β ∘ e₀.symm) S G) ∧
      ∀ (U : Opens (E × Coord c)) (hU : ∀ x ∈ U, x.1 ∈ V)
        (S' : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ)),
        (K.freeOn hU).IsAlgebroid (smoothFrame β U ∘ e₀.symm) S' →
          K.free.Extends (toSmooth hU) S S' →
          (∀ n, 3 ≤ n → ∀ x ∈ ar ((K.freeOn hU).gradedModule ℝ).gr n, S'.q x = 0) ∧
            ∃! G : StrictDGLieAlgebroid ℝ (smoothOn U) (K.freeOn hU).Total,
              (K.freeOn hU).IsShifted (smoothFrame β U ∘ e₀.symm) S' G := by
  have zero : ∀ n, 3 ≤ n → ∀ x ∈ ar (K.free.gradedModule ℝ).gr n, S.q x = 0 :=
    fun _ hn _ hx ↦ FreeComplex.q_eq_zero_of_weight hw linear hn hx
  refine ⟨⟨zero, hS.existsUnique_isShifted zero⟩, fun U hU S' hS' extend ↦ ?_⟩
  have zero' : ∀ n, 3 ≤ n → ∀ x ∈ ar ((K.freeOn hU).gradedModule ℝ).gr n, S'.q x = 0 :=
    fun _ hn _ hx ↦ FreeComplex.q_eq_zero_baseChange extend zero hn hx
  exact ⟨zero', hS'.existsUnique_isShifted zero'⟩

end GradedComplex

end Resolution
