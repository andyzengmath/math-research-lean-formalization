module

public import Resolution.Germs
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Consequences of exactness on germs

An exact finite free resolution bounds the projective dimension of the stalk of the image, and
exactness at the first resolving term gives a finite presentation of this stalk and identifies the
smooth image with the base change of the polynomial image.
-/

@[expose] public section

noncomputable section

open MvPolynomial TopologicalSpace
open scoped Matrix TensorProduct

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c l m n : ℕ}

/-- Dimension shifting along `0 → im B → Rⁿ → im A → 0` for an exact pair of matrices `A`, `B`. -/
private theorem hasProjectiveDimensionLT_range_succ {R : Type} [CommRing R]
    {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin l) R}
    (ex : Function.Exact B.mulVec A.mulVec) {d : ℕ}
    (h : CategoryTheory.HasProjectiveDimensionLT
      (ModuleCat.of R (LinearMap.range B.mulVecLin)) d) :
    CategoryTheory.HasProjectiveDimensionLT
      (ModuleCat.of R (LinearMap.range A.mulVecLin)) (d + 1) := by
  have ker : LinearMap.ker A.mulVecLin.rangeRestrict = LinearMap.range B.mulVecLin := by
    rw [LinearMap.ker_rangeRestrict]
    exact LinearMap.exact_iff.mp ex
  rw [← ker] at h
  have free : CategoryTheory.Projective (ModuleCat.of R (Fin n → R)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  exact (LinearMap.shortExact_shortComplexKer
    A.mulVecLin.surjective_rangeRestrict).hasProjectiveDimensionLT_X₃ d h inferInstance

/-- The image of the first matrix of a finite exact sequence of free modules has projective
dimension less than the length. -/
theorem hasProjectiveDimensionLE_range {R : Type} [CommRing R] {rank : ℕ → ℕ}
    (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {d : ℕ}
    (hd : ∀ i, d + 1 < i → rank i = 0) :
    CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of R (LinearMap.range (D 0).mulVecLin)) d := by
  induction d generalizing rank with
  | zero =>
    refine hasProjectiveDimensionLT_range_succ (ex 0) ?_
    have : IsEmpty (Fin (rank (0 + 1 + 1))) := by
      rw [hd 2 (by lia)]
      infer_instance
    have : Subsingleton (LinearMap.range (D (0 + 1)).mulVecLin) := by
      rw [LinearMap.range_eq_bot.mpr (Subsingleton.elim _ 0)]
      infer_instance
    exact (ModuleCat.isZero_of_subsingleton _).hasProjectiveDimensionLT_zero
  | succ d ih =>
    exact hasProjectiveDimensionLT_range_succ (ex 0)
      (ih (fun i ↦ D (i + 1)) (fun i ↦ ex (i + 1)) fun i hi ↦ hd (i + 1) (by lia))

theorem GradedComplex.projectiveDimensionLE (K : GradedComplex V c) {s : V} {y : Coord c}
    (ex : K.SmoothExact s y) {d : ℕ} (hd : K.length ≤ d + 1) :
    ProjectiveDimensionLE (K.d 0) s y d := by
  exact hasProjectiveDimensionLE_range (fun i ↦ (K.d i).map (toGerm s y)) ex
    fun i hi ↦ K.rank_eq_zero i (hd.trans_lt hi)

/-- The stalks of the smooth image of `A` are isomorphic to those of the smooth image of the first
differential of a complex that starts with `A`. -/
theorem GradedComplex.StartsWith.nonempty_imageEquiv {K : GradedComplex V c} {w₀ : Fin m → ℤ}
    {w₁ : Fin n → ℤ} {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) (s : V)
    (y : Coord c) :
    Nonempty (imageAt (K.d 0) s y ≃ₗ[SmoothGerm ((s : E), y)] imageAt A s y) := by
  obtain ⟨e₀, e₁, -, -, entry⟩ := st
  obtain rfl : A = (K.d 0).submatrix e₀ e₁ := Matrix.ext fun a b ↦ (entry a b).symm
  exact ⟨rangeSubmatrixEquiv ((K.d 0).map (toGerm s y)) e₀ e₁⟩

/-- The projective dimension only depends on the stalk of the image. -/
theorem ProjectiveDimensionLE.of_startsWith {K : GradedComplex V c} {w₀ : Fin m → ℤ}
    {w₁ : Fin n → ℤ} {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) {s : V}
    {y : Coord c} {d : ℕ} (h : ProjectiveDimensionLE (K.d 0) s y d) :
    ProjectiveDimensionLE A s y d := by
  obtain ⟨e⟩ := st.nonempty_imageEquiv s y
  have : CategoryTheory.HasProjectiveDimensionLE
    (ModuleCat.of (SmoothGerm ((s : E), y)) (imageAt (K.d 0) s y)) d := h
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of _ (imageAt (K.d 0) s y)) (N := ModuleCat.of _ (imageAt A s y)) e d

/-- If a complex that starts with `A` is exact on germs at a point, then the stalk of the smooth
image of `A` at this point is finitely presented. -/
theorem GradedComplex.StartsWith.finitePresentation {K : GradedComplex V c} {w₀ : Fin m → ℤ}
    {w₁ : Fin n → ℤ} {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) {s : V}
    {y : Coord c} (ex : K.SmoothExact s y) :
    Module.FinitePresentation (SmoothGerm ((s : E), y)) (imageAt A s y) := by
  obtain ⟨e⟩ := st.nonempty_imageEquiv s y
  let φ := ((K.d 0).map (toGerm s y)).mulVecLin
  have ker : LinearMap.ker φ.rangeRestrict =
      LinearMap.range ((K.d 1).map (toGerm s y)).mulVecLin :=
    φ.ker_rangeRestrict.trans (LinearMap.exact_iff.mp (ex 0))
  have : Module.FinitePresentation (SmoothGerm ((s : E), y)) (imageAt (K.d 0) s y) :=
    Module.finitePresentation_of_surjective _ φ.surjective_rangeRestrict
      (ker ▸ Module.Finite.iff_fg.mp inferInstance)
  exact .of_equiv e

theorem ProjectiveDimensionLE.of_imageAt_eq {q : ℕ} {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin m) (Fin q) (Poly V c)} {s : V} {y : Coord c}
    (eq : imageAt B s y = imageAt A s y) {d : ℕ} (h : ProjectiveDimensionLE B s y d) :
    ProjectiveDimensionLE A s y d := by
  rwa [ProjectiveDimensionLE, ← eq]

/-! ### Base change of a module with generators

A linear map `g : Rᵐ → M` induces a map `Sᵐ → S ⊗[R] M` over an algebra `S`. If `g` is surjective,
then this map is surjective, and the relations over `S` are generated by the relations over `R`. -/

section BaseChange

variable {R : Type} [CommRing R]

/-- The tensor product with an algebra `S` of the map given by a matrix over `R` is the map given by
the image of the matrix over `S`. -/
theorem mulVecLin_comp_piScalarRight (A : Matrix (Fin m) (Fin n) R) (S : Type) [CommRing S]
    [Algebra R S] :
    (A.map (algebraMap R S)).mulVecLin.restrictScalars R ∘ₗ
        (TensorProduct.piScalarRight R R S (Fin n)).toLinearMap =
      (TensorProduct.piScalarRight R R S (Fin m)).toLinearMap ∘ₗ A.mulVecLin.lTensor S := by
  refine TensorProduct.ext' fun s v ↦ funext fun a ↦ ?_
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def, Finset.sum_mul, mul_assoc]

variable (S : Type) [CommRing S] [Algebra R S] {M : Type} [AddCommGroup M] [Module R M]

/-- The map `Sᵐ → S ⊗ M` that is induced by a map `g : Rᵐ → M`. -/
def baseChangeMap (g : (Fin m → R) →ₗ[R] M) : (Fin m → S) →ₗ[S] S ⊗[R] M :=
  g.baseChange S ∘ₗ (TensorProduct.piScalarRight R S S (Fin m)).symm.toLinearMap

/-- The induced map is `a ↦ ∑ᵢ aᵢ ⊗ g(eᵢ)`. -/
theorem baseChangeMap_apply (g : (Fin m → R) →ₗ[R] M) (a : Fin m → S) :
    baseChangeMap S g a = ∑ i, a i ⊗ₜ g (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  simp [baseChangeMap]

/-- Generators of `M` over `R` give generators of `S ⊗ M` over `S`. -/
theorem baseChangeMap_surjective {g : (Fin m → R) →ₗ[R] M} (surj : Function.Surjective g) :
    Function.Surjective (baseChangeMap S g) := by
  rw [baseChangeMap, LinearMap.coe_comp]
  exact (LinearMap.lTensor_surjective S surj).comp (LinearEquiv.surjective _)

/-- Relations over `R` give relations over `S`. -/
theorem baseChangeMap_mulVec {A : Matrix (Fin m) (Fin n) R} {g : (Fin m → R) →ₗ[R] M}
    (zero : g ∘ₗ A.mulVecLin = 0) (w : Fin n → S) :
    baseChangeMap S g (A.map (algebraMap R S) *ᵥ w) = 0 := by
  obtain ⟨t, rfl⟩ := (TensorProduct.piScalarRight R R S (Fin n)).surjective w
  refine (congrArg (baseChangeMap S g) (LinearMap.congr_fun
    (mulVecLin_comp_piScalarRight A S) t)).trans ((congrArg (g.lTensor S)
      (LinearEquiv.symm_apply_apply (TensorProduct.piScalarRight R S S (Fin m)) _)).trans ?_)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, zero, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

/-- If the columns of a matrix over `R` generate the relations between generators of `M`, then they
generate the relations between the generators of `S ⊗ M` over `S`. -/
theorem baseChangeMap_exact {A : Matrix (Fin m) (Fin n) R} {g : (Fin m → R) →ₗ[R] M}
    (ex : Function.Exact A.mulVecLin g) (surj : Function.Surjective g) :
    Function.Exact (A.map (algebraMap R S)).mulVec (baseChangeMap S g) :=
  (Function.Exact.iff_of_ladder_linearEquiv (f₂₃ := g.lTensor S)
    (g₂₃ := (baseChangeMap S g).restrictScalars R) (e₃ := .refl _ _)
    (mulVecLin_comp_piScalarRight A S) (LinearMap.ext fun x ↦ congrArg (g.lTensor S)
      (LinearEquiv.symm_apply_apply (TensorProduct.piScalarRight R S S (Fin m)) x))).mpr
    (lTensor_exact S ex surj)

end BaseChange

/-- The comparison map sends the combination of the columns of `A` with the coefficients `z` to the
matrix of germs applied to `z`. -/
private theorem comparison_baseChangeMap (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V)
    (y : Coord c) (z : Fin n → SmoothGerm ((s : E), y)) :
    letI := germAlgebra s y
    comparison A s y (baseChangeMap _ A.mulVecLin.rangeRestrict z) = A.map (toGerm s y) *ᵥ z := by
  let := germAlgebra s y
  ext a : 1
  have column (b : Fin n) :
      imageToGerm A s y (A.mulVecLin.rangeRestrict (Pi.single b 1)) a = toGerm s y (A a b) :=
    congrArg (toGerm s y) (congrFun (A.mulVec_single_one b) a)
  simp [baseChangeMap_apply, comparison, column, Matrix.mulVec, dotProduct, mul_comm]

theorem range_comparison (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    LinearMap.range (comparison A s y) = imageAt A s y := by
  let := germAlgebra s y
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := baseChangeMap_surjective _ A.mulVecLin.surjective_rangeRestrict t
    exact ⟨z, (comparison_baseChangeMap A s y z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, comparison_baseChangeMap A s y z⟩

theorem comparison_injective {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin n) (Fin l) (Poly V c)} {s : V} {y : Coord c} (zero : A * B = 0)
    (ex : Function.Exact (B.map (toGerm s y)).mulVec (A.map (toGerm s y)).mulVec) :
    Function.Injective (comparison A s y) := by
  let := germAlgebra s y
  refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  obtain ⟨z, rfl⟩ := baseChangeMap_surjective _ A.mulVecLin.surjective_rangeRestrict t
  obtain ⟨w, rfl⟩ := (ex z).mp ((comparison_baseChangeMap A s y z).symm.trans ht)
  exact baseChangeMap_mulVec _ (LinearMap.ext fun v ↦ Subtype.ext (by simp [zero])) w

end Resolution
