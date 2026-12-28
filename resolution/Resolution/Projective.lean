module

public import Resolution.Germs
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Consequences of exactness on germs

An exact finite free resolution bounds the projective dimension of the stalk of the image, and
exactness at the first resolving term identifies the smooth image with the base change of the
polynomial image.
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

/-- The projective dimension only depends on the stalk of the image. -/
theorem ProjectiveDimensionLE.of_startsWith {K : GradedComplex V c} {w₀ : Fin m → ℤ}
    {w₁ : Fin n → ℤ} {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) {s : V}
    {y : Coord c} {d : ℕ} (h : ProjectiveDimensionLE (K.d 0) s y d) :
    ProjectiveDimensionLE A s y d := by
  obtain ⟨e₀, e₁, -, -, entry⟩ := st
  let S := SmoothGerm ((s : E), y)
  have submatrix : A.map (toGerm s y) = ((K.d 0).map (toGerm s y)).submatrix e₀ e₁ := by
    ext1 a b
    simp [entry]
  have eq : imageAt A s y = (imageAt (K.d 0) s y).map
      (LinearEquiv.funCongrLeft S S e₀).toLinearMap := by
    rw [imageAt, submatrix, Matrix.mulVecLin_submatrix, ← LinearMap.comp_assoc,
      LinearMap.range_comp_of_range_eq_top, LinearMap.range_comp]
    · rfl
    · exact (LinearEquiv.funCongrLeft S S e₁.symm).range
  have : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of S (imageAt (K.d 0) s y)) d := h
  rw [ProjectiveDimensionLE, eq]
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of S (imageAt (K.d 0) s y))
    ((LinearEquiv.funCongrLeft S S e₀).submoduleMap (imageAt (K.d 0) s y)) d

theorem ProjectiveDimensionLE.of_imageAt_eq {q : ℕ} {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin m) (Fin q) (Poly V c)} {s : V} {y : Coord c}
    (eq : imageAt B s y = imageAt A s y) {d : ℕ} (h : ProjectiveDimensionLE B s y d) :
    ProjectiveDimensionLE A s y d := by
  rwa [ProjectiveDimensionLE, ← eq]

/-! ### Base change of the image of a matrix

Let `S` be an algebra over `R` and `A` a matrix over `R`. The base change `S ⊗[R] im A` is generated
by the columns of `A`, and a map from it that is given on the columns by the matrix `A` over `S` is
injective when the relations among the columns over `S` come from relations over `R`. -/

section BaseChange

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- The combination of the columns of `A` with coefficients in an `R`-algebra `S`, as an element
of the base change to `S` of the image of `A`. -/
private def columnSum (A : Matrix (Fin m) (Fin n) R) (z : Fin n → S) :
    S ⊗[R] LinearMap.range A.mulVecLin :=
  ∑ b, z b ⊗ₜ[R] A.mulVecLin.rangeRestrict (Pi.single b 1)

/-- A pure tensor whose second factor is `A` applied to `u` is a combination of the columns. -/
private theorem tmul_rangeRestrict (A : Matrix (Fin m) (Fin n) R) (r : S) (u : Fin n → R) :
    r ⊗ₜ[R] A.mulVecLin.rangeRestrict u = columnSum A fun b ↦ u b • r := by
  have expand : u = ∑ b, u b • (Pi.single b 1 : Fin n → R) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [expand]
  simp only [columnSum, map_sum, map_smul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]

/-- Every element of the base change of the image of `A` is a combination of the columns. -/
private theorem columnSum_surjective (A : Matrix (Fin m) (Fin n) R) :
    Function.Surjective (columnSum (S := S) A) := by
  intro t
  induction t with
  | tmul r v =>
    obtain ⟨u, rfl⟩ := A.mulVecLin.surjective_rangeRestrict v
    exact ⟨_, (tmul_rangeRestrict A r u).symm⟩
  | add t t' h h' =>
    obtain ⟨z, rfl⟩ := h
    obtain ⟨z', rfl⟩ := h'
    exact ⟨z + z', by simp [columnSum, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

/-- If `A * B = 0`, the combination of the columns of `A` with coefficients `B *ᵥ w` is zero. -/
private theorem columnSum_mulVec {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin l) R}
    (zero : A * B = 0) (w : Fin l → S) :
    columnSum A (B.map (algebraMap R S) *ᵥ w) = 0 := by
  have column (j : Fin l) : columnSum A (fun b ↦ B b j • w j) = 0 := by
    have relation : A.mulVecLin.rangeRestrict (fun b ↦ B b j) = 0 :=
      Subtype.ext (funext fun a ↦ congrFun (congrFun zero a) j)
    rw [← tmul_rangeRestrict A (w j) fun b ↦ B b j, relation, TensorProduct.tmul_zero]
  calc columnSum A (B.map (algebraMap R S) *ᵥ w)
      = ∑ j, columnSum A (fun b ↦ B b j • w j) := by
        simp only [columnSum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← TensorProduct.sum_tmul]
        simp [Matrix.mulVec, dotProduct, Algebra.smul_def]
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ column j

/-- The base change of the entrywise map on the image of `A` sends a combination of the columns
to the matrix `A` over `S` applied to the coefficients. -/
private theorem liftBaseChange_columnSum (A : Matrix (Fin m) (Fin n) R)
    {f : LinearMap.range A.mulVecLin →ₗ[R] (Fin m → S)}
    (hf : ∀ v a, f v a = algebraMap R S (v.1 a)) (z : Fin n → S) :
    f.liftBaseChange S (columnSum A z) = A.map (algebraMap R S) *ᵥ z := by
  ext a
  have column (b : Fin n) :
      f (A.mulVecLin.rangeRestrict (Pi.single b 1)) a = algebraMap R S (A a b) := by
    simp [hf]
  simp [columnSum, column, Matrix.mulVec, dotProduct, mul_comm]

/-- A linear map on the base change of the image of `A` that sends a combination of the columns to
the matrix `A` over `S` applied to the coefficients is injective if every relation among the
columns over `S` is generated by the columns of a matrix `B` with `A * B = 0`. -/
private theorem injective_of_columnSum {A : Matrix (Fin m) (Fin n) R}
    {B : Matrix (Fin n) (Fin l) R} (zero : A * B = 0)
    (ex : Function.Exact (B.map (algebraMap R S)).mulVec (A.map (algebraMap R S)).mulVec)
    {f : S ⊗[R] LinearMap.range A.mulVecLin →ₗ[S] (Fin m → S)}
    (hf : ∀ z, f (columnSum A z) = A.map (algebraMap R S) *ᵥ z) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun t ht ↦ ?_
  obtain ⟨z, rfl⟩ := columnSum_surjective A t
  obtain ⟨w, rfl⟩ := (ex z).mp ((hf z).symm.trans ht)
  exact columnSum_mulVec zero w

end BaseChange

/-- The comparison map sends a combination of the columns of `A` to the matrix of germs applied
to the coefficients. -/
private theorem comparison_columnSum (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c)
    (z : Fin n → SmoothGerm ((s : E), y)) :
    letI := germAlgebra s y
    comparison A s y (columnSum A z) = A.map (toGerm s y) *ᵥ z :=
  let := germAlgebra s y
  liftBaseChange_columnSum A (f := imageToGerm A s y) (fun _ _ ↦ rfl) z

theorem range_comparison (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    LinearMap.range (comparison A s y) = imageAt A s y := by
  let := germAlgebra s y
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := columnSum_surjective A t
    exact ⟨z, (comparison_columnSum A s y z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨columnSum A z, comparison_columnSum A s y z⟩

theorem comparison_injective {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin n) (Fin l) (Poly V c)} {s : V} {y : Coord c} (zero : A * B = 0)
    (ex : Function.Exact (B.map (toGerm s y)).mulVec (A.map (toGerm s y)).mulVec) :
    Function.Injective (comparison A s y) := by
  let := germAlgebra s y
  exact injective_of_columnSum zero ex (comparison_columnSum A s y)

end Resolution
