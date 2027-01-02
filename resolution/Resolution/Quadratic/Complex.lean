module

public import Resolution.Analysis.Local
public import Resolution.Quadratic.Regular
public import Resolution.Germs
public import Resolution.Relative
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The exterior complex of a family of quadratic forms

Let `B` be a matrix of smooth functions on `V` whose rank is at least `n - 1` at every parameter.
The contraction with the covector `f = B ξ`, where `ξ` is the normal variable, is exact on the
exterior powers of degree at least two, over the smooth germs at every point of the tube and over
the polynomials in every real fibre. No assumption is made on the variation of rank and signature.
Symmetry of `B` is not needed here; it is used for the bracket of the vector fields.
-/

@[expose] public section

noncomputable section

open MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}

/-- The components `fᵢ = ∑ⱼ Bᵢⱼ ξⱼ` of the covector `B(ξ, ·)`: linear forms in the normal variables
with smooth coefficients. -/
def gradient (B : Matrix (Fin n) (Fin n) (smoothOn V)) (i : Fin n) : Poly V n :=
  ∑ j, C (B i j) * X j

/-- The quadratic forms have rank at least `n - 1` at every parameter. -/
def CorankLEOne (B : Matrix (Fin n) (Fin n) (smoothOn V)) : Prop :=
  ∀ s : V, n ≤ (B.map (evalAt s)).rank + 1

/-- Diagonal forms with at most one zero on the diagonal at every parameter have corank at most
one. -/
theorem corankLEOne_diagonal {d : Fin n → smoothOn V}
    (h : ∀ s, ∃ i, ∀ j, j ≠ i → (d j).1 s ≠ 0) : CorankLEOne (Matrix.diagonal d) := by
  intro s
  obtain ⟨i, hi⟩ := h s
  have le := Fintype.card_subtype_mono (· ≠ i) (fun j ↦ (d j).1 s ≠ 0) hi
  have card : Fintype.card {j // j ≠ i} = Fintype.card (Fin n) - 1 := Set.card_ne_eq i
  rw [card, Fintype.card_fin] at le
  have rank := Matrix.rank_diagonal fun j ↦ evalAt s (d j)
  rw [Matrix.diagonal_map (map_zero _)]
  exact Nat.le_add_of_sub_le (le.trans rank.ge)

/-- The covector `B(ξ, ·)` over the smooth germs at a point of the tube. -/
def germCovector (B : Matrix (Fin n) (Fin n) (smoothOn V)) (s : V) (y : Coord n) :
    Module.Dual (SmoothGerm ((s : E), y)) (Fin n → SmoothGerm ((s : E), y)) :=
  covector fun i ↦ toGerm s y (gradient B i)

/-- The values of the covector on the standard basis vectors are the germs of its components. -/
theorem germCovector_single (B : Matrix (Fin n) (Fin n) (smoothOn V)) (s : V) (y : Coord n)
    (i : Fin n) : germCovector B s y (Pi.single i 1) = toGerm s y (gradient B i) := by
  simp [germCovector, Pi.single_apply]

/-- A numbering of the subsets of `Fin n` with `k` elements. -/
def enumerate (n k : ℕ) : Fin (n.choose k) ≃ Set.powersetCard (Fin n) k :=
  (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin])).symm

/-- The components of the covector `B(ξ, ·)` are linear forms. -/
private theorem isHomogeneous_gradient (B : Matrix (Fin n) (Fin n) (smoothOn V)) (i : Fin n) :
    (gradient B i).IsHomogeneous 1 :=
  .sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (B i j) j

/-- The matrices of the contraction with a covector whose components are linear forms have linear
forms as entries. -/
private theorem isHomogeneous_koszulMatrix {R : Type} [CommRing R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ i, (g i).IsHomogeneous 1) (k : ℕ)
    (J : Set.powersetCard (Fin n) k) (I : Set.powersetCard (Fin n) (k + 1)) :
    (koszulMatrix g k J I).IsHomogeneous 1 := by
  refine .sum _ _ _ fun a _ ↦ ?_
  split_ifs
  · obtain h | h := neg_one_pow_eq_or (MvPolynomial (Fin n) R) (J.1.filter (· < a)).card
    · simpa [h] using hg a
    · simpa [h] using (hg a).neg
  · exact isHomogeneous_zero _ _ _

/-- The exterior complex `⋀¹ ← ⋀² ← ⋯ ← ⋀ⁿ` of a family of quadratic forms, as a complex of graded
free modules. The term `Fᵢ` is `⋀ⁱ⁺¹` in weight `i - 1`; so `F₀` stands for the vertical vector
fields, and the differentials are the contractions with `B(ξ, ·)`. -/
def quadraticComplex (B : Matrix (Fin n) (Fin n) (smoothOn V)) : GradedComplex V n where
  rank i := n.choose (i + 1)
  weight i _ := (i : ℤ) - 1
  d i := (koszulMatrix (gradient B) (i + 1)).submatrix (enumerate n (i + 1)) (enumerate n (i + 2))
  homogeneous i := by
    intro J I k ne
    have degree := not_imp_comm.mp
      (isHomogeneous_koszulMatrix (isHomogeneous_gradient B) (i + 1) _ _).coeff_eq_zero ne
    rw [degree]
    push_cast
    ring
  length := n - 1
  rank_eq_zero i hi := Nat.choose_eq_zero_of_lt (by lia)

variable {B : Matrix (Fin n) (Fin n) (smoothOn V)}

/-- A matrix of corank at most one takes all vectors of some basis except the last one to linearly
independent vectors. -/
theorem exists_basis_of_corank {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : n + 1 ≤ A.rank + 1) :
    ∃ b : Module.Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ),
      LinearIndependent ℝ fun i : Fin n ↦ A *ᵥ b i.castSucc := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank
    ((Nat.le_of_succ_le_succ hA).trans_eq A.finrank_range_mulVecLin.symm)
  choose v hv using fun i ↦ (w i).2
  have image : LinearIndependent ℝ fun i ↦ A.mulVecLin (v i) := by
    simp only [hv]
    exact hw.map' (LinearMap.range A.mulVecLin).subtype (Submodule.ker_subtype _)
  obtain ⟨u, hu⟩ := exists_linearIndependent_snoc_of_lt_finrank (image.of_comp _) (by simp)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hu (by simp), ?_⟩
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Fin.snoc_castSucc]
  exact image

/-- The images of the members of a basis of `ℝⁿ` under a ring homomorphism `ℝ → R` form a basis
of `Rⁿ`. -/
private theorem exists_basis_map {R : Type} [CommRing R] (φ : ℝ →+* R)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    ∃ b' : Module.Basis (Fin n) R (Fin n → R), ∀ i a, b' i a = φ (b i a) := by
  have inv (e e' : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
      (e.toMatrix e').map φ * (e'.toMatrix e).map φ = 1 := by
    rw [← Matrix.map_mul, e.toMatrix_mul_toMatrix_flip, Matrix.map_one _ φ.map_zero φ.map_one]
  refine ⟨(Pi.basisFun R (Fin n)).map
    (Matrix.toLin'OfInv (inv b (Pi.basisFun ℝ _)) (inv (Pi.basisFun ℝ _) b)), fun i a ↦ ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact congrFun (Matrix.mulVec_single_one _ i) a

/-- On the zero module contraction is exact in every positive degree. -/
theorem contract_exact_zero {R : Type} [CommRing R] (f : Module.Dual R (Fin 0 → R))
    (k : ℕ) : Function.Exact (contract f (k + 1)) (contract f k) := by
  have : IsEmpty (Set.powersetCard (Fin 0) (k + 1)) := by
    rw [← not_nonempty_iff, Set.powersetCard.nonempty_iff]
    simp
  have := ((Pi.basisFun R (Fin 0)).exteriorPower (k + 1)).repr.toEquiv.subsingleton
  intro z
  rw [Subsingleton.elim z 0, map_zero]
  exact iff_of_true rfl ⟨0, map_zero _⟩

/-- Exactness of the images of the exterior complex under a ring homomorphism is exactness of the
contraction with the image of the covector. -/
theorem exact_quadraticComplex_iff {R : Type} [CommRing R] (φ : Poly V n →+* R) (i : ℕ) :
    Function.Exact (((quadraticComplex B).d (i + 1)).map φ).mulVec
        (((quadraticComplex B).d i).map φ).mulVec ↔
      Function.Exact (contract (covector fun a ↦ φ (gradient B a)) (i + 2))
        (contract (covector fun a ↦ φ (gradient B a)) (i + 1)) := by
  rw [← koszulMatrix_exact_iff, ← koszulMatrix_map, ← koszulMatrix_map]
  exact exact_submatrix_iff ((koszulMatrix (gradient B) (i + 1)).map φ)
    ((koszulMatrix (gradient B) (i + 2)).map φ) _ _ _

/-- The components of the covector of a product `P * B` are the combinations of the components of
the covector of `B` whose coefficients are the rows of `P`. -/
private theorem gradient_mul (P B : Matrix (Fin n) (Fin n) (smoothOn V)) (i : Fin n) :
    gradient (P * B) i = ∑ a, C (P i a) * gradient B a := by
  simp only [gradient, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

/-- Let the corank of `B(s)` be at most one. Then there are linear forms `f'ᵢ` with the following
properties: all of them except the last one have linearly independent coefficients at `s`, they are
linearly independent at every parameter at which `B` is nondegenerate, and for every ring
homomorphism `φ` their images `φ f'ᵢ` are the values of the covector with the components `φ fᵢ` on
some basis. -/
theorem exists_adapted_basis {B : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)} {s : V}
    (hB : n ≤ (B.map (evalAt s)).rank) :
    ∃ B' : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V),
      (LinearIndependent ℝ fun (i : Fin n) j ↦ (B' i.castSucc j).1 s) ∧
      (∀ t : V, (B.map (evalAt t)).det ≠ 0 → (B'.map (evalAt t)).det ≠ 0) ∧
      ∀ {R : Type} [CommRing R] (φ : Poly V (n + 1) →+* R),
        ∃ b : Module.Basis (Fin (n + 1)) R (Fin (n + 1) → R),
          ∀ i, covector (fun a ↦ φ (gradient B a)) (b i) = φ (gradient B' i) := by
  obtain ⟨b, hb⟩ := exists_basis_of_corank (A := (B.map (evalAt s))ᵀ) (by
    rw [Matrix.rank_transpose]
    exact Nat.succ_le_succ hB)
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V) :=
    fun i a ↦ algebraMap ℝ (smoothOn V) (b i a)
  refine ⟨P * B, ?_, fun t ht ↦ ?_, fun φ ↦ ?_⟩
  · convert hb using 3 with i j
    rw [← evalAt_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (map_mul _ _ _).trans (mul_comm _ _)
  · rw [Matrix.map_mul, Matrix.det_mul]
    refine mul_ne_zero ?_ ht
    have : P.map (evalAt t) = ((Pi.basisFun ℝ _).toMatrix b)ᵀ := by
      ext i a
      rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      rfl
    rw [this, Matrix.det_transpose]
    exact ((Pi.basisFun ℝ _).isUnit_det b).ne_zero
  · obtain ⟨b', hb'⟩ := exists_basis_map (φ.comp (C.comp (algebraMap ℝ (smoothOn V)))) b
    refine ⟨b', fun i ↦ ?_⟩
    simp only [covector_apply, hb', gradient_mul, map_sum, map_mul]
    rfl

/-- The components of the covector as functions on the tube. -/
theorem value_gradient (B : Matrix (Fin n) (Fin n) (smoothOn V)) (i : Fin n)
    {x : E × Coord n} (h : x.1 ∈ V) :
    value (gradient B i) x = ∑ j, (B i j).1 ⟨x.1, h⟩ * x.2 j := by
  simp [value_of_mem _ h, fibre, gradient]

/-- The components of the covector of a family of diagonal forms. -/
theorem value_gradient_diagonal {b : Fin n → smoothOn V} (i : Fin n) (s : V) (y : Coord n) :
    value (gradient (Matrix.diagonal b) i) ((s : E), y) = (b i).1 s * y i := by
  have eq : gradient (Matrix.diagonal b) i = C (b i) * X i := by
    simp [gradient, Matrix.diagonal_apply, apply_ite C]
  rw [eq, value_of_mem _ s.2]
  simp [fibre]

/-- The vertical derivative of a component of the covector is given by the coefficients. -/
theorem fderiv_value_gradient (B : Matrix (Fin n) (Fin n) (smoothOn V)) (i : Fin n)
    (s : V) (y η : Coord n) :
    fderiv ℝ (value (gradient B i)) ((s : E), y) (0, η) = ∑ j, (B i j).1 s * η j := by
  have diff : DifferentiableAt ℝ (value (gradient B i)) ((s : E), y) :=
    (smoothNear_value _ s y).differentiableAt
  have left := diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (s : E) y)
  let L : Coord n →L[ℝ] ℝ := ∑ j, (B i j).1 s • ContinuousLinearMap.proj j
  have right : HasFDerivAt (value (gradient B i) ∘ fun z ↦ ((s : E), z)) L y := by
    refine L.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    simp [L, value_gradient B i (x := ((s : E), z)) s.2]
  simpa [L] using congrArg (· η) (left.unique right)

/-- If the coefficients of some components of the covector are linearly independent at `s`, then
these components have linearly independent differentials at the points over `s`. -/
theorem linearIndependent_fderiv {r : ℕ} {e : Fin r → Fin n} {s : V}
    (h : LinearIndependent ℝ fun i j ↦ (B (e i) j).1 s) (y : Coord n) :
    LinearIndependent ℝ fun i ↦ fderiv ℝ (value (gradient B (e i))) ((s : E), y) := by
  let T : (E × Coord n →L[ℝ] ℝ) →ₗ[ℝ] Fin n → ℝ :=
    LinearMap.pi fun j ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : E), Pi.single j 1)).toLinearMap
  refine .of_comp T ?_
  convert h using 3 with i j
  refine (fderiv_value_gradient B (e i) s y (Pi.single j 1)).trans ?_
  simp [Pi.single_apply]

/-- A polynomial that does not vanish at a point has an invertible germ there. -/
theorem isUnit_toGerm {P : Poly V n} {s : V} {y : Coord n}
    (h : value P ((s : E), y) ≠ 0) : IsUnit (toGerm s y P) :=
  isUnit_germAt (hf := smoothNear_value P s y) h

/-- At the points `(s, y)` for which `y` does not belong to the radical of `B(s)` the contraction
with `B(ξ, ·)` is exact over smooth germs in all exterior degrees. No condition on the corank is
necessary. -/
theorem germ_contract_exact_of_mulVec_ne_zero {s : V} {y : Coord n}
    (ne : B.map (evalAt s) *ᵥ y ≠ 0) (k : ℕ) :
    Function.Exact (contract (germCovector B s y) (k + 1)) (contract (germCovector B s y) k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  refine contract_exact_of_isUnit _ (v := Pi.single i 1) ?_ k
  rw [germCovector_single]
  exact isUnit_toGerm (by rwa [value_gradient B i (x := ((s : E), y)) s.2])

/-- In corank at most one, the contraction with `B(ξ, ·)` is exact over smooth germs in every
exterior degree at least two, at every point of the tube. -/
theorem germ_contract_exact [FiniteDimensional ℝ E] (hB : CorankLEOne B) (s : V) (y : Coord n)
    (k : ℕ) : Function.Exact (contract (germCovector B s y) (k + 2))
      (contract (germCovector B s y) (k + 1)) := by
  obtain _ | n := n
  · exact contract_exact_zero _ (k + 1)
  obtain ⟨B', indep, -, adapted⟩ := exists_adapted_basis (Nat.le_of_succ_le_succ (hB s))
  obtain ⟨b, hb⟩ := adapted (toGerm s y)
  by_cases h : ∃ i : Fin n, value (gradient B' i.castSucc) ((s : E), y) ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine contract_exact_of_isUnit _ (v := b i.castSucc) ?_ (k + 1)
    rw [germCovector, hb]
    exact isUnit_toGerm hi
  · push Not at h
    let : Algebra ℚ (SmoothGerm ((s : E), y)) := (((toGerm s y).comp
      (C.comp (algebraMap ℝ (smoothOn V)))).comp (algebraMap ℚ ℝ)).toAlgebra
    refine contract_exact_of_isRegularFamily b _ ?_ k
    simp only [germCovector, hb]
    exact isRegularFamily_germ (fun i ↦ smoothNear_value _ s y) h (linearIndependent_fderiv indep y)

/-- If the corank of `B(s)` is at most one, the exterior complex is exact over polynomials in the
real fibre over `s`, at every term after `F₀`. No condition on the other parameters is necessary. -/
theorem quadraticComplex_fibreExact_of_rank {s : V} (hB : n ≤ (B.map (evalAt s)).rank + 1) :
    (quadraticComplex B).FibreExact s := by
  intro i
  rw [exact_quadraticComplex_iff]
  obtain _ | n := n
  · exact contract_exact_zero _ (i + 1)
  obtain ⟨B', indep, -, adapted⟩ := exists_adapted_basis (Nat.le_of_succ_le_succ hB)
  obtain ⟨b, hb⟩ := adapted (fibre s)
  refine contract_exact_of_isRegularFamily b _ ?_ i
  simp only [hb]
  convert isRegularFamily_linear indep using 2 with j
  simp [gradient, fibre]

/-- In corank at most one, the exterior complex is exact over polynomials in every real fibre, at
every term after `F₀`. -/
theorem quadraticComplex_fibreExact (hB : CorankLEOne B) (s : V) :
    (quadraticComplex B).FibreExact s :=
  quadraticComplex_fibreExact_of_rank (hB s)

/-- In corank at most one, the exterior complex is exact over smooth germs at every point of the
tube, at every term after `F₀`. -/
theorem quadraticComplex_smoothExact [FiniteDimensional ℝ E] (hB : CorankLEOne B) (s : V)
    (y : Coord n) : (quadraticComplex B).SmoothExact s y :=
  fun i ↦ (exact_quadraticComplex_iff (toGerm s y) i).mpr (germ_contract_exact hB s y i)

/-- The polynomial images of a family of quadratic forms of corank at most one satisfy (H-real). -/
theorem quadraticComplex_hreal (hB : CorankLEOne B) :
    HReal ((quadraticComplex B).weight 1) ((quadraticComplex B).d 0) :=
  (quadraticComplex B).hreal (quadraticComplex_fibreExact hB) 0

end Resolution
