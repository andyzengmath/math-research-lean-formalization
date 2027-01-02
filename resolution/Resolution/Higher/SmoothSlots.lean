module

public import Resolution.Higher.Operations
public import Resolution.Higher.SmoothComparison
public import Resolution.Higher.TaylorParts

/-!
# Taylor polynomials of operations with smooth coefficients

Let `K` and `K'` be graded complexes on a tube, and let `U` be an open set of the tube that contains
the zero section. An operation over the smooth functions on `U` has coefficients `f (s, y)`, the
coefficients of the frame elements in its values on frame elements. The projection `π_v` of
Section 8 of the paper replaces the coefficient `f` of a frame element of weight `w'` in the value
on frame elements of the weights `w₁, …, wₙ` by the homogeneous normal Taylor polynomial `τ_d f` of
the degree `d = v + w₁ + ⋯ + wₙ - w'`.

This file defines the result as an operation with polynomial coefficients,
`GradedComplex.taylorProj`. On the words of total weight `D` over the polynomials it is the
component of weight `D + v` of the Taylor expansion of the operation (`GradedComplex.taylorTotal`).
The formula for the coefficients is `GradedComplex.nary_taylorProj`. The operation is multilinear
(`GradedComplex.taylorProj_mem_operations`) and has the weight `v`
(`GradedComplex.hasWeight_taylorProj`).

Homogeneous matrices commute with the components of the Taylor expansion (`taylorVec_mulVec`),
because the Taylor polynomials of the product with a homogeneous polynomial are the products with
the Taylor polynomials (`taylorComponent_toSmooth_mul`). So the projections commute with the
differential (`GradedComplex.taylorProj_differential`) and with the root map
(`GradedComplex.root_taylorProj_apply`). The projections as maps on the operations over the smooth
functions are treated in `Resolution.Higher.SmoothProjection`.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TopologicalSpace
open scoped Matrix

namespace Resolution

/-! ### The Taylor polynomials of vectors of smooth functions -/

section Vectors

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c m n : ℕ}
  {O : Opens (E × Coord c)} [FiniteDimensional ℝ E] (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O)

/-- The Taylor polynomials of the product with a homogeneous polynomial `P` of degree `d`: the
product of `P` with the Taylor polynomial of degree `e` is the Taylor polynomial of degree `d + e`
of the product. -/
theorem taylorComponent_toSmooth_mul (hV : ∀ x ∈ O, x.1 ∈ V) {d : ℤ} {P : Poly V c}
    (hP : P ∈ polyPiece ℝ (smoothOn V) c d) (e : ℤ) (f : smoothOn O) :
    taylorComponent hO (d + e) (toSmooth hV P * f) = P * taylorComponent hO e f := by
  rw [taylorComponent_mul]
  simp only [taylorComponent_toSmooth]
  by_cases h : 0 ≤ d ∧ 0 ≤ e
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_Icc.2 (by omega)) fun a _ ha ↦ by
      rw [decompose_of_mem_ne _ hP (Ne.symm ha), zero_mul], decompose_of_mem_same _ hP,
      add_sub_cancel_left]
  · refine (Finset.sum_eq_zero fun a ha ↦ ?_).trans ?_
    · rw [Finset.mem_Icc] at ha
      rw [decompose_of_mem_ne _ hP (by omega), zero_mul]
    · rcases not_and_or.1 h with h | h
      · have : P = 0 := MvPolynomial.ext _ _ fun l ↦ by
          by_contra hl
          have := hP l hl
          omega
        rw [this, zero_mul]
      · rw [taylorComponent_eq_zero hO (by omega), mul_zero]

/-- The component of weight `D` of the Taylor expansion of a vector of smooth functions: the entry
with the weight `w b` is replaced by its homogeneous Taylor polynomial of degree `D - w b`. -/
def taylorVec (w : Fin n → ℤ) (D : ℤ) : (Fin n → smoothOn O) →ₗ[ℝ] Fin n → Poly V c where
  toFun x b := taylorComponent hO (D - w b) (x b)
  map_add' x y := funext fun b ↦ map_add _ (x b) (y b)
  map_smul' r x := funext fun b ↦ map_smul _ r (x b)

theorem taylorVec_apply (w : Fin n → ℤ) (D : ℤ) (x : Fin n → smoothOn O) (b : Fin n) :
    taylorVec hO w D x b = taylorComponent hO (D - w b) (x b) := rfl

/-- A homogeneous matrix commutes with the components of the Taylor expansion. -/
theorem taylorVec_mulVec (hV : ∀ x ∈ O, x.1 ∈ V) {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}
    {A : Matrix (Fin m) (Fin n) (Poly V c)} (hA : Homogeneous w₀ w₁ A) (D : ℤ)
    (x : Fin n → smoothOn O) :
    taylorVec hO w₀ D (A.map (toSmooth hV) *ᵥ x) = A *ᵥ taylorVec hO w₁ D x := by
  refine funext fun a ↦ ?_
  change taylorComponent hO (D - w₀ a) (∑ b, toSmooth hV (A a b) * x b) =
    ∑ b, A a b * taylorComponent hO (D - w₁ b) (x b)
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have := taylorComponent_toSmooth_mul hO hV (P := A a b) (d := w₁ b - w₀ a)
    (fun l hl ↦ hA a b l hl) (D - w₁ b) (x b)
  rwa [show w₁ b - w₀ a + (D - w₁ b) = D - w₀ a by ring] at this

end Vectors

/-! ### The projections of operations with smooth coefficients -/

namespace GradedComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c : ℕ} {U : Opens (E × Coord c)} {hU : ∀ x ∈ U, x.1 ∈ V}
  (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U)

section Total

variable (K : GradedComplex V c)

/-- The component of weight `D` of the Taylor expansion of an element over the smooth functions on
`U`: the coefficient of a frame element of weight `w` is replaced by its homogeneous Taylor
polynomial of degree `D - w`. -/
def taylorTotal (D : ℤ) : (K.freeOn hU).Total →ₗ[ℝ] K.free.Total where
  toFun x i := taylorVec zero (K.weight (i + 1)) D (x i)
  map_add' x y := funext fun i ↦ map_add _ (x i) (y i)
  map_smul' r x := funext fun i ↦ map_smul _ r (x i)

variable {K}

theorem taylorTotal_apply (D : ℤ) (x : (K.freeOn hU).Total) (i : ℕ) (b : Fin (K.rank (i + 1))) :
    K.taylorTotal zero D x i b = taylorComponent zero (D - K.weight (i + 1) b) (x i b) := rfl

theorem taylorTotal_mem (D : ℤ) (x : (K.freeOn hU).Total) :
    K.taylorTotal zero D x ∈ K.free.weightPart K.weight ℝ D :=
  FreeComplex.mem_weightPart.2 fun _ _ l hl ↦ taylorComponent_mem zero _ _ l hl

/-- The components of the Taylor expansion of an element over the polynomials are its components of
the given weights. -/
theorem taylorTotal_totalMap (D : ℤ) (x : K.free.Total) :
    K.taylorTotal zero D (K.free.totalMap (toSmooth hU) x) =
      decompose (K.free.weightPart K.weight ℝ) x D := by
  refine funext fun i ↦ funext fun b ↦ MvPolynomial.ext _ _ fun l ↦ ?_
  refine Eq.trans ?_ (FreeComplex.coeff_decompose_weightPart (F := K.free) (w := K.weight) x D i b
    l).symm
  refine (congrArg (fun P : Poly V c ↦ P.coeff l)
    (taylorComponent_toSmooth zero hU _ (x i b))).trans ?_
  exact coeff_decompose_polyPiece _ _ _

theorem taylorTotal_smul {d : ℤ} {P : Poly V c} (hP : P ∈ polyPiece ℝ (smoothOn V) c d) (D : ℤ)
    (x : (K.freeOn hU).Total) :
    K.taylorTotal zero (d + D) (toSmooth hU P • x) = P • K.taylorTotal zero D x := by
  refine funext fun i ↦ funext fun b ↦ ?_
  have := taylorComponent_toSmooth_mul zero hU hP (D - K.weight (i + 1) b) (x i b)
  rwa [← add_sub_assoc] at this

theorem taylorTotal_differential (D : ℤ) (x : (K.freeOn hU).Total) :
    K.taylorTotal zero D ((K.freeOn hU).differential x) =
      K.free.differential (K.taylorTotal zero D x) :=
  funext fun i ↦ taylorVec_mulVec zero hU (K.homogeneous (i + 1)) D (x (i + 1))

/-- The root map commutes with the components of the Taylor expansion, where the frame of `F₀` has
its weights. -/
theorem root_taylorTotal (D : ℤ) (x : (K.freeOn hU).Total) :
    K.free.root (K.taylorTotal zero D x) =
      taylorVec zero (K.weight 0) D ((K.freeOn hU).root x) :=
  (taylorVec_mulVec zero hU (K.homogeneous 0) D (x 0)).symm

theorem taylorTotal_mem_gr (D : ℤ) {i : ℤ} {x : (K.freeOn hU).Total}
    (hx : x ∈ ((K.freeOn hU).gradedModule ℝ).gr i) :
    K.taylorTotal zero D x ∈ (K.free.gradedModule ℝ).gr i := fun l hl ↦
  (congrArg (taylorVec zero (K.weight (l + 1)) D) (hx l hl)).trans (map_zero _)

end Total

variable {K K' : GradedComplex V c}

/-- **The projection to the weight `v` for operations with smooth coefficients**, with values in the
operations with polynomial coefficients. Let `f` be an operation over the smooth functions on `U`.
On the words of total weight `D` over the polynomials the map `taylorProj zero v f` is the component
of weight `D + v` of the Taylor expansion of `f`. -/
def taylorProj (v : ℤ) :
    (GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total) →ₗ[ℝ]
      GSym (K.free.gradedModule ℝ).gr →ₗ[ℝ] K'.free.Total :=
  byWeight (K.free.compatible_weightPart K.weight) (fun D ↦ K'.taylorTotal zero (D + v)) ∘ₗ
    LinearMap.lcomp ℝ _ (GSym.map (K.free.totalMap (toSmooth hU))
      (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem).toLinearMap

variable {v w : ℤ} {f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total}

theorem taylorProj_apply {D : ℤ} {b : GSym (K.free.gradedModule ℝ).gr}
    (hb : b ∈ wordWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ) D) :
    taylorProj zero v f b = K'.taylorTotal zero (D + v) (f (GSym.map (K.free.totalMap (toSmooth hU))
      (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem b)) :=
  byWeight_apply _ _ _ hb

/-- The operation `taylorProj zero v f` has the weight `v`. -/
theorem hasWeight_taylorProj (v : ℤ)
    (f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total) :
    HasWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ)
      (K'.free.weightPart K'.weight ℝ) v (taylorProj zero v f) := fun D b hb ↦ by
  rw [taylorProj_apply zero hb]
  exact taylorTotal_mem zero _ _

/-- **The formula for the projection to the weight `v`.** The coefficient of a frame element of
weight `w'` in the value of `taylorProj zero v f` on frame elements is the homogeneous normal Taylor
polynomial of degree `v + ∑ w - w'` of the coefficient of `f`, where the sum is over the weights of
the inputs. -/
theorem nary_taylorProj (v : ℤ)
    (f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total) {n : ℕ}
    (x : Fin n → Σ i, Fin (K.rank (i + 1))) (i : ℕ) (b : Fin (K'.rank (i + 1))) :
    nary (K.free.gradedModule ℝ).gr (taylorProj zero v f) (fun j ↦ K.free.frameElement (x j)) i b =
      taylorComponent zero (v + ∑ j, K.weight ((x j).1 + 1) (x j).2 - K'.weight (i + 1) b)
        (nary ((K.freeOn hU).gradedModule ℝ).gr f
          (fun j ↦ (K.freeOn hU).frameElement (x j)) i b) := by
  have h := FreeComplex.map_prod_frameElement (F := K.free) (k := ℝ) (toSmooth hU) x
  rw [nary, taylorProj_apply zero (FreeComplex.prod_frameElement_mem_wordWeight (F := K.free) x), h,
    taylorTotal_apply, add_comm v]
  rfl

/-- The projections of multilinear operations are multilinear. -/
theorem taylorProj_mem_operations (v : ℤ)
    (hf : f ∈ (K.freeOn hU).operations ℝ (K'.freeOn hU)) :
    taylorProj zero v f ∈ K.free.operations ℝ K'.free := by
  refine (FreeComplex.mem_operations_iff 0).2 ?_
  refine isLin_byWeight (𝓦 := K.free.gradedModule ℝ) (𝒰 := K.free.weightPart K.weight ℝ)
    (𝒜 := polyPiece ℝ (smoothOn V) c) (K.free.compatible_weightPart K.weight)
    FreeComplex.ofComm_gr_le_iSup_polyPiece
    (fun hP hx ↦ (K.free.isWeightedModule_weightPart K.weight).smul_mem hP hx) ?_
  intro i d P _ hP e x b
  have hj := FreeComplex.isBaseChange_totalMap (k := ℝ) K.free (toSmooth hU)
  have e₁ : GSym.map (K.free.totalMap (toSmooth hU)) hj.map_mem (ι _ (P • x) * b) =
      ι _ (toSmooth hU P • K.free.totalMap (toSmooth hU) x) *
        GSym.map (K.free.totalMap (toSmooth hU)) hj.map_mem b :=
    (GSym.map_ι_mul _ _ _ _).trans (congrArg (fun y ↦ ι _ y * _) (hj.map_smul P x))
  rw [zero_mul, Int.negOnePow_zero, one_smul, add_assoc, LinearMap.lcomp_apply,
    LinearMap.lcomp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, e₁, hf,
    taylorTotal_smul zero hP, GSym.map_ι_mul]

/-- The projections preserve the degree of an operation. -/
theorem isHomog_taylorProj {m : ℤ} (v : ℤ)
    (hf : IsHomog (gr ((K.freeOn hU).gradedModule ℝ).gr) ((K'.freeOn hU).gradedModule ℝ).gr m f) :
    IsHomog (gr (K.free.gradedModule ℝ).gr) (K'.free.gradedModule ℝ).gr m (taylorProj zero v f) :=
  fun i _ hb ↦ byWeight_mem (K.free.compatible_weightPart K.weight) _
    (S := ((K'.freeOn hU).gradedModule ℝ).gr (i + m)) (S' := (K'.free.gradedModule ℝ).gr (i + m))
    (fun _ hb ↦ hf i _ (GSym.map_mem_wt _ _ _ hb)) (fun _ _ hx ↦ taylorTotal_mem_gr zero _ hx) hb

/-- On the extension of an operation `g` with polynomial coefficients the projection agrees with the
projection `weightProj` of `g`, which replaces the coefficients by their homogeneous components. -/
theorem taylorProj_of_extends {g : GSym (K.free.gradedModule ℝ).gr →ₗ[ℝ] K'.free.Total}
    (h : ∀ b, f (GSym.map (K.free.totalMap (toSmooth hU))
      (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem b) =
        K'.free.totalMap (toSmooth hU) (g b)) (v : ℤ) :
    taylorProj zero v f = weightProj (K.free.compatible_weightPart K.weight)
      (K'.free.weightPart K'.weight ℝ) v g :=
  hom_ext_wordWeight (K.free.compatible_weightPart K.weight) fun D b hb ↦ by
    rw [taylorProj_apply zero hb, weightProj_apply _ hb, h, taylorTotal_totalMap]

private theorem taylorProj_differential_comp (v : ℤ)
    (f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total) :
    taylorProj zero v ((K'.freeOn hU).differential.restrictScalars ℝ ∘ₗ f) =
      K'.free.differential.restrictScalars ℝ ∘ₗ taylorProj zero v f :=
  hom_ext_wordWeight (K.free.compatible_weightPart K.weight) fun _ _ hb ↦
    (taylorProj_apply zero hb).trans <| (taylorTotal_differential zero _ _).trans
      (congrArg K'.free.differential (taylorProj_apply zero hb)).symm

private theorem taylorProj_comp_der (v : ℤ)
    (f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total) :
    taylorProj zero v (f ∘ₗ der ((K.freeOn hU).differential.restrictScalars ℝ)) =
      taylorProj zero v f ∘ₗ der (K.free.differential.restrictScalars ℝ) := by
  have hc := K.free.compatible_weightPart K.weight (k := ℝ)
  refine hom_ext_wordWeight hc fun D b hb ↦ ?_
  have hb' : der (K.free.differential.restrictScalars ℝ) b ∈
      wordWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ) D :=
    der_mem_wordWeight hc K.free.isHomog_differential
      (fun _ _ hx ↦ FreeComplex.differential_mem_weightPart K.homogeneous hx) hb
  refine (taylorProj_apply zero hb).trans (Eq.trans ?_ (taylorProj_apply zero hb').symm)
  exact congrArg (fun z ↦ K'.taylorTotal zero (D + v) (f z))
    (FreeComplex.map_der_differential (F := K.free) (toSmooth hU) b).symm

/-- The projections commute with the differential of operations of degree `m`. -/
theorem taylorProj_differential (m v : ℤ)
    (f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total) :
    taylorProj zero v ((K'.freeOn hU).differential.restrictScalars ℝ ∘ₗ f -
        m.negOnePow • (f ∘ₗ der ((K.freeOn hU).differential.restrictScalars ℝ))) =
      K'.free.differential.restrictScalars ℝ ∘ₗ taylorProj zero v f -
        m.negOnePow • (taylorProj zero v f ∘ₗ der (K.free.differential.restrictScalars ℝ)) := by
  rw [map_sub, map_units_smul, taylorProj_differential_comp, taylorProj_comp_der]

/-- The projections commute with the root map. On a word of total weight `D` the root of the
projection is the component of weight `D + v` of the Taylor expansion of the root of `f`, where the
frame of `F₀` has its weights. -/
theorem root_taylorProj_apply {D : ℤ} {b : GSym (K.free.gradedModule ℝ).gr}
    (hb : b ∈ wordWeight (K.free.gradedModule ℝ).gr (K.free.weightPart K.weight ℝ) D) :
    K'.free.root (taylorProj zero v f b) = taylorVec zero (K'.weight 0) (D + v)
      ((K'.freeOn hU).root (f (GSym.map (K.free.totalMap (toSmooth hU))
        (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem b))) := by
  rw [taylorProj_apply zero hb, root_taylorTotal]

end GradedComplex

end Resolution
