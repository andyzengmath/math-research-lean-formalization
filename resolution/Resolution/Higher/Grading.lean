module

public import Resolution.Higher.Complex
public import Resolution.Higher.Transfer
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Structures of weight zero on homogeneous complexes

Let `F` be a finite exact complex of free modules over a ring of polynomials, with frames of integer
weights and homogeneous matrices. Let the derivations of the polynomials that define the anchor
commute, be linearly independent and have weights, and let the image of the anchor be closed under
the commutator. If the ground ring contains `ℚ`, then `F` has the structure of an `L∞`-algebroid
with the given differential and anchor all of whose brackets have the weight zero. The differential
and the anchor have the weight zero by the homogeneity of the matrices
(`FreeComplex.differential_mem_weightPart`, `FreeComplex.anchor_apply_mem`).
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym MvPolynomial
open scoped Matrix

namespace Resolution

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {c m n : ℕ}

/-! ### Polynomials of given degree -/

variable (k S c) in
/-- The polynomials that are homogeneous of degree `d`, for an integer `d`. They are zero if `d` is
negative. -/
def polyPiece (d : ℤ) : Submodule k (MvPolynomial (Fin c) S) where
  carrier := {P | ∀ l, P.coeff l ≠ 0 → (l.degree : ℤ) = d}
  add_mem' {P Q} hP hQ l h := by
    by_cases hPl : P.coeff l = 0
    · exact hQ l fun hQl ↦ h (by simp [hPl, hQl])
    · exact hP l hPl
  zero_mem' l h := absurd (by simp) h
  smul_mem' r P hP l h := hP l fun e ↦ h (by simp [e])

/-- These are the weighted homogeneous polynomials of Mathlib for the integer weight `1` of every
variable. -/
private theorem grading_polyPiece_eq (d : ℤ) : polyPiece k S c d =
    (weightedHomogeneousSubmodule S (fun _ : Fin c ↦ (1 : ℤ)) d).restrictScalars k := by
  have weight (l : Fin c →₀ ℕ) : Finsupp.weight (fun _ ↦ (1 : ℤ)) l = l.degree := by
    simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]
  exact Submodule.ext fun P ↦ forall_congr' fun l ↦ by rw [weight]

theorem mul_mem_polyPiece {d e : ℤ} {P Q : MvPolynomial (Fin c) S} (hP : P ∈ polyPiece k S c d)
    (hQ : Q ∈ polyPiece k S c e) : P * Q ∈ polyPiece k S c (d + e) := by
  rw [grading_polyPiece_eq] at hP hQ ⊢
  exact IsWeightedHomogeneous.mul hP hQ

/-- The polynomials form a graded module; the degrees are integers. -/
theorem isInternal_polyPiece : IsInternal (polyPiece k S c) := by
  rw [funext grading_polyPiece_eq]
  exact (weightedDecomposition S fun _ : Fin c ↦ (1 : ℤ)).isInternal

instance : Decomposition (polyPiece k S c) := isInternal_polyPiece.chooseDecomposition

/-! ### Vectors of given weight -/

/-- The vectors of total weight `D` for the frame weights `w`. -/
def vecPiece (k : Type) [CommRing k] [Algebra k S] (w : Fin n → ℤ) (D : ℤ) :
    Submodule k (Fin n → MvPolynomial (Fin c) S) :=
  Submodule.pi Set.univ fun b ↦ polyPiece k S c (D - w b)

theorem mem_vecPiece {w : Fin n → ℤ} {D : ℤ} {x : Fin n → MvPolynomial (Fin c) S} :
    x ∈ vecPiece k w D ↔ ∀ b, x b ∈ polyPiece k S c (D - w b) := by
  simp [vecPiece, Submodule.mem_pi]

theorem Homogeneous.mulVec_mem {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}
    {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) S)} (hA : Homogeneous w₀ w₁ A) {D : ℤ}
    {x : Fin n → MvPolynomial (Fin c) S} (hx : x ∈ vecPiece k w₁ D) :
    A *ᵥ x ∈ vecPiece k w₀ D := by
  rw [mem_vecPiece] at hx ⊢
  intro a
  change ∑ b, A a b * x b ∈ polyPiece k S c (D - w₀ a)
  refine sum_mem fun b _ ↦ ?_
  have := mul_mem_polyPiece (k := k) (P := A a b) (d := w₁ b - w₀ a) (fun l h ↦ hA a b l h) (hx b)
  rwa [show w₁ b - w₀ a + (D - w₁ b) = D - w₀ a by ring] at this

theorem isInternal_vecPiece (w : Fin n → ℤ) : IsInternal (vecPiece (S := S) (c := c) k w) :=
  isInternal_pi (fun b ↦ isInternal_shift isInternal_polyPiece (w b)) Finset.univ (by simp)

instance (w : Fin n → ℤ) : Decomposition (vecPiece (S := S) (c := c) k w) :=
  (isInternal_vecPiece w).chooseDecomposition

namespace FreeComplex

variable (F : FreeComplex (MvPolynomial (Fin c) S)) (w : ∀ i, Fin (F.rank i) → ℤ)

/-- The elements of normal weight `D`: the coefficient of a frame element of weight `w` is
homogeneous of degree `D - w`. -/
def weightPart (k : Type) [CommRing k] [Algebra k S] (D : ℤ) : Submodule k F.Total :=
  Submodule.pi Set.univ fun i ↦ vecPiece k (w (i + 1)) D

variable {F w} in
theorem mem_weightPart {D : ℤ} {x : F.Total} :
    x ∈ F.weightPart w k D ↔ ∀ i b l, (x i b).coeff l ≠ 0 → (l.degree : ℤ) = D - w (i + 1) b := by
  simp only [weightPart, Submodule.mem_pi, Set.mem_univ, true_imp_iff, mem_vecPiece]
  rfl

theorem isInternal_weightPart : IsInternal (F.weightPart w k) :=
  isInternal_pi (fun i ↦ isInternal_vecPiece (w (i + 1))) (Finset.range F.length)
    fun _ hi ↦ F.eq_zero_of_length_le (by simpa using hi)

instance : Decomposition (F.weightPart w k) := (F.isInternal_weightPart w).chooseDecomposition

/-- The components of given weight of an element of `Fᵢ₊₁` lie in `Fᵢ₊₁`. -/
theorem compatible_weightPart : Compatible (F.gradedModule k).gr (F.weightPart w k) :=
  fun n x hx d i hi ↦ by
    have := map_decompose_of_homog (𝒳 := F.weightPart w k) (𝒴 := vecPiece k (w (i + 1)))
      (f := LinearMap.proj (R := k) i) (fun _ _ hx ↦ hx i trivial) x d
    rwa [LinearMap.proj_apply, LinearMap.proj_apply, hx i hi, decompose_zero] at this

end FreeComplex

/-! ### Frames of derivations -/

/-- The derivations `D a` commute and are linearly independent, and `D a` maps the homogeneous
polynomials of degree `d` to homogeneous polynomials of degree `d + w a`. -/
structure IsWeightedFrame (w : Fin n → ℤ)
    (D : Fin n → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)) : Prop where
  comm : ∀ a b, ⁅D a, D b⁆ = 0
  independent : LinearIndependent (MvPolynomial (Fin c) S) D
  mem : ∀ a {d : ℤ} {P}, P ∈ polyPiece k S c d → D a P ∈ polyPiece k S c (d + w a)

variable {w : Fin n → ℤ}
  {D : Fin n → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}

/-- The commutator of two combinations of the frame of the weights `d` and `e` has the weight
`d + e`. -/
theorem IsWeightedFrame.frameBracket_mem (hD : IsWeightedFrame w D) {d e : ℤ}
    {u v : Fin n → MvPolynomial (Fin c) S} (hu : u ∈ vecPiece k w d) (hv : v ∈ vecPiece k w e) :
    frameBracket D u v ∈ vecPiece k w (d + e) := by
  rw [mem_vecPiece] at hu hv ⊢
  intro a
  refine sum_mem fun b _ ↦ sub_mem ?_ ?_
  · have := mul_mem_polyPiece (hu b) (hD.mem b (hv a))
    rwa [show d - w b + (e - w a + w b) = d + e - w a by ring] at this
  · have := mul_mem_polyPiece (hv b) (hD.mem b (hu a))
    rwa [show e - w b + (d - w a + w b) = d + e - w a by ring] at this

/-- A combination of the frame of weight `d` raises the degree of a polynomial by `d`. -/
theorem IsWeightedFrame.sum_smul_mem (hD : IsWeightedFrame w D) {d e : ℤ}
    {u : Fin n → MvPolynomial (Fin c) S} (hu : u ∈ vecPiece k w d) {P : MvPolynomial (Fin c) S}
    (hP : P ∈ polyPiece k S c e) : (∑ a, u a • D a) P ∈ polyPiece k S c (e + d) := by
  rw [mem_vecPiece] at hu
  rw [_root_.sum_apply]
  refine sum_mem fun b _ ↦ ?_
  have := mul_mem_polyPiece (hu b) (hD.mem b hP)
  rwa [show d - w b + (e + w b) = e + d by ring] at this

/-! ### Existence of structures of weight zero -/

namespace FreeComplex

variable {F : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}
  {D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}

theorem differential_mem_weightPart (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) {d : ℤ}
    {x : F.Total} (hx : x ∈ F.weightPart w k d) : F.differential x ∈ F.weightPart w k d :=
  fun i _ ↦ (hF (i + 1)).mulVec_mem (hx (i + 1) trivial)

theorem matrix_mulVec_mem (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) {d : ℤ} {x : F.Total}
    (hx : x ∈ F.weightPart w k d) : F.d 0 *ᵥ x 0 ∈ vecPiece k (w 0) d :=
  (hF 0).mulVec_mem (hx 0 trivial)

/-- The first matrix maps the component of weight `d` of an element to the component of weight `d`
of its image. -/
theorem matrix_mulVec_decompose (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (x : F.Total)
    (d : ℤ) : F.d 0 *ᵥ (decompose (F.weightPart w k) x d : F.Total) 0 =
      decompose (vecPiece k (w 0)) (F.d 0 *ᵥ x 0) d :=
  let f : F.Total →ₗ[MvPolynomial (Fin c) S] _ := (F.d 0).mulVecLin ∘ₗ LinearMap.proj 0
  map_decompose_of_homog (𝒴 := vecPiece k (w 0)) (f := f.restrictScalars k)
    (fun _ _ hx ↦ matrix_mulVec_mem hF hx) x d

/-- The anchor has weight zero: the anchor of an element of weight `e` maps the homogeneous
polynomials of degree `d` to homogeneous polynomials of degree `d + e`. -/
theorem anchor_apply_mem (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (hD : IsWeightedFrame (w 0) D) {d e : ℤ} {x : F.Total} (hx : x ∈ F.weightPart w k e)
    {P : MvPolynomial (Fin c) S} (hP : P ∈ polyPiece k S c d) :
    F.anchor D x P ∈ polyPiece k S c (d + e) :=
  hD.sum_smul_mem (matrix_mulVec_mem hF hx) hP

/-- The commutator of the anchors of elements of given weights is the anchor of an element whose
weight is their sum. -/
theorem exists_anchor_eq_lie (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (hD : IsWeightedFrame (w 0) D)
    (closed : ∀ X ∈ LinearMap.range (F.anchor D), ∀ Y ∈ LinearMap.range (F.anchor D),
      ⁅X, Y⁆ ∈ LinearMap.range (F.anchor D)) {d e : ℤ} {x z : F.Total}
    (hx : x ∈ F.weightPart w k d) (hz : z ∈ F.weightPart w k e) :
    ∃ y ∈ F.weightPart w k (d + e), F.anchor D y = ⁅F.anchor D x, F.anchor D z⁆ := by
  obtain ⟨y, hy⟩ := closed _ (LinearMap.mem_range_self _ x) _ (LinearMap.mem_range_self _ z)
  -- the coefficients of the bracket in the frame have the right weight
  have coeffs : F.d 0 *ᵥ y 0 = frameBracket D (F.d 0 *ᵥ x 0) (F.d 0 *ᵥ z 0) :=
    hD.independent.fintypeLinearCombination_injective (hy.trans (lie_sum_smul hD.comm _ _))
  refine ⟨decompose (F.weightPart w k) y (d + e), SetLike.coe_mem _, Eq.trans ?_ hy⟩
  rw [anchor_apply, anchor_apply, matrix_mulVec_decompose hF, coeffs, decompose_of_mem_same _
    (hD.frameBracket_mem (matrix_mulVec_mem hF hx) (matrix_mulVec_mem hF hz))]

section Range

variable (closed : ∀ X ∈ LinearMap.range (F.anchor D), ∀ Y ∈ LinearMap.range (F.anchor D),
  ⁅X, Y⁆ ∈ LinearMap.range (F.anchor D))
  (hp : ∀ i, ∀ x ∈ (F.gradedModule k).gr i,
    (F.anchor D).rangeRestrict.restrictScalars k x ∈
      (DGModule.ofDerivations (LinearMap.range (F.anchor D))).gr i)

/-- The brackets of the image on words of weight `d` are the images of elements of weight `d`. -/
theorem exists_anchor_eq_bracket (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (hD : IsWeightedFrame (w 0) D) {d : ℤ} {c : GSym (F.gradedModule k).gr}
    (hc : c ∈ wordWeight (F.gradedModule k).gr (F.weightPart w k) d) :
    ∃ y ∈ F.weightPart w k d,
      (F.anchor D).rangeRestrict y =
        (LInfAlgebroid.ofDerivations _ closed).q (GSym.map _ hp c) := by
  induction hc using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, ey⟩ := ha
    obtain ⟨z, hz, ez⟩ := hb
    exact ⟨y + z, add_mem hy hz, by rw [map_add, ey, ez, map_add, map_add]⟩
  | smul r a _ ha =>
    obtain ⟨y, hy, ey⟩ := ha
    refine ⟨r • y, Submodule.smul_mem _ r hy, ?_⟩
    rw [LinearMap.map_smul_of_tower, ey, map_smul (GSym.map _ hp)]
    exact (LinearMap.map_smul (LInfAlgebroid.ofDerivations _ closed).q r _).symm
  | mem c hc =>
    cases hc with
    | one =>
      exact ⟨0, zero_mem _, by rw [map_one, map_zero, (LInfAlgebroid.ofDerivations _ closed).q_one]⟩
    | @cons i d e x c hx hx' hc =>
      obtain ⟨y, hy, ey⟩ := exists_anchor_eq_lie hF hD closed hx'
        (letter_mem_of_mem_wordWeight (Submodule.subset_span hc))
      refine ⟨y, hy, Subtype.ext ?_⟩
      rw [GSym.map_ι_mul, LInfAlgebroid.ofDerivations_q_ι_mul, letter_map hp]
      exact ey

/-- The action of the image on a coefficient of degree `d` along a word of weight `e` has degree
`d + e`. -/
theorem ofDerivations_Q_map_mem (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (hD : IsWeightedFrame (w 0) D) {d e : ℤ} {P : MvPolynomial (Fin c) S}
    (hP : P ∈ polyPiece k S c d) {b : GSym (F.gradedModule k).gr}
    (hb : b ∈ wordWeight (F.gradedModule k).gr (F.weightPart w k) e) :
    (LInfAlgebroid.ofDerivations _ closed).Q P (GSym.map _ hp b) ∈ polyPiece k S c (d + e) := by
  rw [(LInfAlgebroid.strictAnchor_ofDerivations _ closed).Q_apply,
    LInfAlgebroid.ofDerivations_Q_ι, letter_map hp,
    show (Cdga.ofComm k (MvPolynomial (Fin c) S)).d P = 0 from rfl, smul_zero, zero_add]
  exact anchor_apply_mem hF hD (letter_mem_of_mem_wordWeight hb) hP

end Range

/-- The weights are compatible with the data of the transfer theorem for the anchor. -/
theorem isWeighted (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (ex : F.Exact)
    (hD : IsWeightedFrame (w 0) D)
    (closed : ∀ X ∈ LinearMap.range (F.anchor D), ∀ Y ∈ LinearMap.range (F.anchor D),
      ⁅X, Y⁆ ∈ LinearMap.range (F.anchor D)) :
    IsWeighted (polyPiece k S c) (F.weightPart w k) (F.dgModule k ex.d_mul_d)
      (LInfAlgebroid.ofDerivations _ closed) (F.anchor D).rangeRestrict
      (anchor_mem_ofDerivations (F.anchor D).mem_range_self) := by
  refine ⟨F.compatible_weightPart w, fun i P hP d ↦ ?_, fun {d e P x} hP hx ↦ ?_,
    differential_mem_weightPart hF, fun x hx d ↦ ?_,
    fun d b hb ↦ exists_anchor_eq_bracket closed _ hF hD hb,
    fun hP e b hb ↦ ofDerivations_Q_map_mem closed _ hF hD hP hb⟩
  · rcases Cdga.mem_ofComm_gr.1 hP with rfl | rfl
    · exact Cdga.mem_ofComm_gr.2 (.inl rfl)
    · rw [decompose_zero]; exact zero_mem _
  · simp only [weightPart, Submodule.mem_pi, Set.mem_univ, true_imp_iff, mem_vecPiece] at hx ⊢
    intro i b
    have := mul_mem_polyPiece hP (hx i b)
    rwa [show d + (e - w (i + 1) b) = d + e - w (i + 1) b by ring] at this
  · rw [rangeRestrict_anchor_eq_zero_iff hD.independent] at hx ⊢
    rw [matrix_mulVec_decompose hF, hx, decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]

/-- **Existence of structures of weight zero.** Let `k` contain `ℚ`, and let `F` be an exact complex
with homogeneous matrices over a polynomial ring. Let `D` be a family of commuting and independent
derivations with the weights of the frame of `F₀`, and let the image of the anchor for `D` be closed
under the commutator. Then the complex has the structure of an `L∞`-algebroid with the given
differential and anchor all of whose brackets have weight zero. -/
theorem exists_isAlgebroid [Algebra ℚ k] (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (ex : F.Exact) (hD : IsWeightedFrame (w 0) D)
    (closed : ∀ X ∈ LinearMap.range (F.anchor D), ∀ Y ∈ LinearMap.range (F.anchor D),
      ⁅X, Y⁆ ∈ LinearMap.range (F.anchor D)) :
    ∃ s : LInfAlgebroid (F.gradedModule k), F.IsAlgebroid D s ∧
      HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0 s.q := by
  obtain ⟨𝓑, h𝓑⟩ := exists_dualBasis_of_projective (F.gradedModule k) (b := -1)
    fun i hi ↦ F.degreePart_eq_bot_of_nonneg k (by lia)
  obtain ⟨𝓝, h𝓝⟩ := ex.exists_isAcyclicKernel k (F.anchor D).rangeRestrict
    (rangeRestrict_anchor_eq_zero_iff hD.independent)
  obtain ⟨s, hs, hsp, hsw⟩ := (isWeighted hF ex hD closed).exists_lInfAlgebroid
    (Cdga.isFormAlgebra_ofComm k _).isNonneg 𝓑 h𝓑
    (fun j hj ↦ F.degreePart_eq_bot_of_lt k hj) (LinearMap.surjective_rangeRestrict (F.anchor D))
    (fun x ↦ by
      rw [LInfAlgebroid.ofDerivations_q_ι]
      refine (rangeRestrict_anchor_eq_zero_iff hD.independent _).2 ?_
      change F.d 0 *ᵥ (F.d (0 + 1) *ᵥ x (0 + 1)) = 0
      rw [Matrix.mulVec_mulVec, ex.d_mul_d, Matrix.zero_mulVec]) h𝓝
  exact ⟨s, .of_isStrictHom hs closed _ hsp, hsw⟩

end FreeComplex

end Resolution
