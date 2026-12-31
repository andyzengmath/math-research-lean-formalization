module

public import Resolution.Quadratic.Model
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Changes of the frame of the bundle

The differential, the anchor and the bracket of a quadratic form do not depend on the frame of the
bundle. This is proved over one ring of functions. In the paper it shows that the operations defined
in local frames agree on overlaps, and so define the dg Lie algebroid of Proposition 9.3 on the
whole bundle; the bundle itself does not occur here.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped Matrix

namespace Resolution

section Map

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The contraction of the image of an exterior element under a linear map. -/
private theorem contractLeft_map_apply (f : M →ₗ[R] N) (φ : Module.Dual R N)
    (x : ExteriorAlgebra R M) :
    contractLeft φ (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (contractLeft (φ ∘ₗ f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    have hm : ExteriorAlgebra.map f (ι 0 m) = ι 0 (f m) := ExteriorAlgebra.map_apply_ι f m
    rw [contractLeft_ι_mul, map_mul, hm, contractLeft_ι_mul, hx, map_sub, map_smul, map_mul, hm,
      LinearMap.comp_apply]

/-- The grading involution commutes with the map induced by a linear map. -/
private theorem involute_map_apply (f : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    involute (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (involute x) := by
  have key : involute.comp (ExteriorAlgebra.map f) = (ExteriorAlgebra.map f).comp involute := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)
    have hm : ExteriorAlgebra.map f (ι 0 m) = ι 0 (f m) := ExteriorAlgebra.map_apply_ι f m
    change involute (ExteriorAlgebra.map f (ι 0 m)) = ExteriorAlgebra.map f (involute (ι 0 m))
    rw [hm, involute_ι, involute_ι, map_neg, hm]
  exact DFunLike.congr_fun key x

/-- The component of degree one of the image of an exterior element under a linear map. -/
private theorem ιInv_map_apply (f : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ιInv (ExteriorAlgebra.map f x) = f (ExteriorAlgebra.ιInv x) :=
  LinearMap.congr_fun (ExteriorAlgebra.ιInv_comp_map f) x

end Map

section Matrix

variable {R : Type} [CommRing R] {n : ℕ}

/-- A derivation that annihilates the entries of the matrix `g` commutes with the map of exterior
algebras induced by `g`. -/
private theorem onCoefficients_map_toLin' {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R]
    (X : Derivation 𝕜 R R) {g : Matrix (Fin n) (Fin n) R} (hX : ∀ i j, X (g i j) = 0)
    (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients X (ExteriorAlgebra.map (Matrix.toLin' g) x) =
      ExteriorAlgebra.map (Matrix.toLin' g) (onCoefficients X x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    have one : onCoefficients X (1 : ExteriorAlgebra R (Fin n → R)) = 0 := by
      simpa using onCoefficients_mul X (1 : ExteriorAlgebra R (Fin n → R)) 1
    simp [Algebra.algebraMap_eq_smul_one, onCoefficients_smul_right, one]
  | ι v =>
    rw [ExteriorAlgebra.map_apply_ι, onCoefficients_ι, onCoefficients_ι,
      ExteriorAlgebra.map_apply_ι]
    congr 1
    funext i
    simp [Matrix.mulVec, dotProduct, hX]
  | mul x y hx hy =>
    rw [map_mul, onCoefficients_mul, onCoefficients_mul, hx, hy, map_add, map_mul, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The contraction with a coordinate of the image of an exterior element under a matrix. -/
private theorem lower_map_toLin' (g : Matrix (Fin n) (Fin n) R) (i : Fin n)
    (x : ExteriorAlgebra R (Fin n → R)) :
    lower i (ExteriorAlgebra.map (Matrix.toLin' g) x) =
      ∑ k, g i k • ExteriorAlgebra.map (Matrix.toLin' g) (lower k x) := by
  have key : LinearMap.proj i ∘ₗ Matrix.toLin' g =
      ∑ k, g i k • (LinearMap.proj k : (Fin n → R) →ₗ[R] R) := by
    refine LinearMap.ext fun v ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  simp only [lower]
  rw [contractLeft_map_apply, key]
  simp

/-- The substitution of `∑ₖ gᵢₖ pₖ` and `∑ₗ gⱼₗ qₗ` for the factors in a sum of products with the
coefficients `B` changes the coefficients to `gᵀ B g`. -/
private theorem sum_smul_mul_substitution {E : Type} [Ring E] [Algebra R E]
    (B g : Matrix (Fin n) (Fin n) R) (p q : Fin n → E) :
    ∑ i, ∑ j, B i j • ((∑ k, g i k • p k) * ∑ l, g j l • q l) =
      ∑ k, ∑ l, (gᵀ * B * g) k l • (p k * q l) := by
  have left (i j : Fin n) : B i j • ((∑ k, g i k • p k) * ∑ l, g j l • q l) =
      ∑ k, ∑ l, (g i k * (B i j * g j l)) • (p k * q l) := by
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul, mul_left_comm]
  have right (k l : Fin n) : (gᵀ * B * g) k l • (p k * q l) =
      ∑ i, ∑ j, (g i k * (B i j * g j l)) • (p k * q l) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_smul]
  simp only [left, right]
  simpa only [Fintype.sum_prod_type] using Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (x y : Fin n × Fin n) ↦
      (g x.1 y.1 * (B x.1 x.2 * g x.2 y.2)) • (p y.1 * q y.2))

/-- The bracket defined by `B` of the images of two exterior elements under the matrix `g` is the
image of the bracket defined by `gᵀ B g`. -/
private theorem bigBracket_map_toLin' (B g : Matrix (Fin n) (Fin n) R)
    (x y : ExteriorAlgebra R (Fin n → R)) :
    bigBracket B (ExteriorAlgebra.map (Matrix.toLin' g) x)
        (ExteriorAlgebra.map (Matrix.toLin' g) y) =
      ExteriorAlgebra.map (Matrix.toLin' g) (bigBracket (gᵀ * B * g) x y) := by
  simp only [bigBracket_apply, lower_map_toLin', map_sum, map_smul, map_mul, involute_map_apply]
  exact sum_smul_mul_substitution B g _ _

end Matrix

namespace QuadraticData

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] {n : ℕ} (A : QuadraticData 𝕜 R n)
  {g h : Matrix (Fin n) (Fin n) R}

/-- The entries of the inverse of a matrix that is constant along the fibres are constant along the
fibres. -/
theorem vertical_inverse (hg : h * g = 1) (const : ∀ i j k, A.vertical i (g j k) = 0)
    (i j k : Fin n) : A.vertical i (h j k) = 0 := by
  have key : h.map (A.vertical i) * g = 0 := by
    ext a b
    have hab := congrArg (A.vertical i) (congrFun₂ hg a b)
    simpa [Matrix.mul_apply, const, Matrix.one_apply, apply_ite (A.vertical i), mul_comm]
      using hab
  have zero : h.map (A.vertical i) = 0 := by
    rw [← mul_one (h.map _), ← mul_eq_one_comm.1 hg, ← mul_assoc, key, zero_mul]
  exact congrFun₂ zero j k

/-- A combination of the fibre derivatives, applied to a function. -/
private theorem sum_smul_vertical_apply (c : Fin n → R) (a : R) :
    (∑ k, c k • A.vertical k) a = ∑ k, c k * A.vertical k a := A.field_apply c a

/-- The fibre derivatives of the new frame commute. -/
private theorem changeFrame_vertical_comm (hg : h * g = 1)
    (const : ∀ i j k, A.vertical i (g j k) = 0) (i j : Fin n) :
    ⁅∑ k, h k i • A.vertical k, ∑ k, h k j • A.vertical k⁆ = 0 := by
  ext a
  have comm (k l : Fin n) : A.vertical k (A.vertical l a) = A.vertical l (A.vertical k a) := by
    have := DFunLike.congr_fun (A.vertical_comm k l) a
    rwa [Derivation.commutator_apply, zero_apply, sub_eq_zero] at this
  simp only [Derivation.commutator_apply, sum_smul_vertical_apply, map_sum, Derivation.leibniz,
    vertical_inverse A hg const, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero,
    Finset.mul_sum]
  rw [zero_apply, sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [comm l k, mul_left_comm]

/-- The fibre derivatives of the new frame are dual to the new fibre coordinates. -/
private theorem changeFrame_vertical_coordinate (hg : h * g = 1)
    (const : ∀ i j k, A.vertical i (g j k) = 0) (i j : Fin n) :
    (∑ k, h k i • A.vertical k) ((g *ᵥ A.coordinate) j) = if i = j then 1 else 0 := by
  have hgh : g * h = 1 := mul_eq_one_comm.1 hg
  have hij : ∑ k, h k i * g j k = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using congrFun₂ hgh j i
  simpa [Matrix.mulVec, dotProduct, const, A.vertical_coordinate] using hij

/-- The new coefficients of the form are constant along the fibres. -/
private theorem changeFrame_vertical_form (hg : h * g = 1)
    (const : ∀ i j k, A.vertical i (g j k) = 0) (i j k : Fin n) :
    (∑ k, h k i • A.vertical k) ((hᵀ * A.form * h) j k) = 0 := by
  simp [Matrix.mul_apply, A.vertical_form, vertical_inverse A hg const]

/-- The new matrix of the form is symmetric. -/
private theorem changeFrame_symm (h : Matrix (Fin n) (Fin n) R) :
    (hᵀ * A.form * h).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, A.symm.eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The same functions, derivatives and forms in another frame. A vector with the components `v` in
the old frame has the components `g v` in the new one, where the matrix `g` is constant along the
fibres and has the inverse `h`. -/
def changeFrame (hg : h * g = 1) (const : ∀ i j k, A.vertical i (g j k) = 0) :
    QuadraticData 𝕜 R n where
  coordinate := g *ᵥ A.coordinate
  vertical i := ∑ j, h j i • A.vertical j
  form := hᵀ * A.form * h
  vertical_comm := by exact changeFrame_vertical_comm A hg const
  vertical_coordinate := by exact changeFrame_vertical_coordinate A hg const
  vertical_form := by exact changeFrame_vertical_form A hg const
  symm := by exact changeFrame_symm A h

variable (hg : h * g = 1) (const : ∀ i j k, A.vertical i (g j k) = 0)

/-- The components of the covector `B(ξ, ·)` in the new frame. -/
private theorem changeFrame_gradient_eq :
    (A.changeFrame hg const).gradient = A.gradient ᵥ* h := by
  have (A : QuadraticData 𝕜 R n) : A.gradient = A.form *ᵥ A.coordinate := rfl
  rw [this, this, ← Matrix.mulVec_transpose]
  change (hᵀ * A.form * h) *ᵥ (g *ᵥ A.coordinate) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ h g, hg, Matrix.mul_one, Matrix.mulVec_mulVec]

/-- The new components of the covector `B(ξ, ·)` represent the same covector. -/
theorem changeFrame_gradient (v : Fin n → R) :
    ∑ i, (A.changeFrame hg const).gradient i * (g *ᵥ v) i = ∑ i, A.gradient i * v i := by
  change (A.changeFrame hg const).gradient ⬝ᵥ (g *ᵥ v) = A.gradient ⬝ᵥ v
  rw [changeFrame_gradient_eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hg,
    Matrix.one_mulVec]

/-- The new components of a vertical derivation represent the same derivation. -/
theorem changeFrame_field (v : Fin n → R) :
    (A.changeFrame hg const).field (g *ᵥ v) = A.field v := by
  have (A : QuadraticData 𝕜 R n) (w : Fin n → R) : A.field w = ∑ i, w i • A.vertical i := rfl
  rw [this, this]
  change ∑ i, (g *ᵥ v) i • ∑ j, h j i • A.vertical j = _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (h *ᵥ g *ᵥ v) j = v j := by rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
  rw [← Finset.sum_smul, ← hj]
  exact congrArg (· • A.vertical j) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- The contraction with `B(ξ, ·)` does not depend on the frame. -/
private theorem changeFrame_contraction (a : ExteriorAlgebra R (Fin n → R)) :
    (A.changeFrame hg const).contraction (ExteriorAlgebra.map (Matrix.toLin' g) a) =
      ExteriorAlgebra.map (Matrix.toLin' g) (A.contraction a) := by
  have same : covector (A.changeFrame hg const).gradient ∘ₗ Matrix.toLin' g =
      covector A.gradient := by
    refine LinearMap.ext fun v ↦ ?_
    simpa only [LinearMap.comp_apply, covector_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      mul_comm] using A.changeFrame_gradient hg const v
  rw [contraction, contractLeft_map_apply, same, contraction]

/-- The anchor does not depend on the frame. -/
theorem changeFrame_anchor (a : ExteriorAlgebra R (Fin n → R)) :
    (A.changeFrame hg const).anchor (ExteriorAlgebra.map (Matrix.toLin' g) a) = A.anchor a := by
  simp only [anchor, LinearMap.comp_apply]
  rw [changeFrame_contraction, ιInv_map_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    changeFrame_field]

/-- The differential does not depend on the frame. -/
theorem changeFrame_differential (a : ExteriorAlgebra R (Fin n → R)) :
    (A.changeFrame hg const).differential (ExteriorAlgebra.map (Matrix.toLin' g) a) =
      ExteriorAlgebra.map (Matrix.toLin' g) (A.differential a) := by
  simp only [differential, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [changeFrame_contraction, ιInv_map_apply, map_sub, ExteriorAlgebra.map_apply_ι]

/-- The anchor annihilates the functions that are constant along the fibres. -/
private theorem anchor_apply_eq_zero {r : R} (hr : ∀ i, A.vertical i r = 0)
    (a : ExteriorAlgebra R (Fin n → R)) : A.anchor a r = 0 := by
  change (∑ i, ExteriorAlgebra.ιInv (A.contraction a) i • A.vertical i) r = 0
  simp only [sum_smul_vertical_apply, hr, mul_zero, Finset.sum_const_zero]

/-- The matrix of the form in the old frame, computed from the matrix in the new frame. -/
private theorem transpose_mul_changeFrame_form_mul :
    gᵀ * (A.changeFrame hg const).form * g = A.form := by
  change gᵀ * (hᵀ * A.form * h) * g = A.form
  calc gᵀ * (hᵀ * A.form * h) * g = (h * g)ᵀ * A.form * (h * g) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A.form := by rw [hg, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- The bracket does not depend on the frame. -/
theorem changeFrame_bracket (a b : ExteriorAlgebra R (Fin n → R)) :
    (A.changeFrame hg const).bracket (ExteriorAlgebra.map (Matrix.toLin' g) a)
        (ExteriorAlgebra.map (Matrix.toLin' g) b) =
      ExteriorAlgebra.map (Matrix.toLin' g) (A.bracket a b) := by
  have kill (x : ExteriorAlgebra R (Fin n → R)) (i j : Fin n) : A.anchor x (g i j) = 0 :=
    A.anchor_apply_eq_zero (fun k ↦ const k i j) x
  rw [bracket_apply, bracket_apply, changeFrame_anchor, changeFrame_anchor, bigBracket_map_toLin',
    transpose_mul_changeFrame_form_mul, onCoefficients_map_toLin' _ (kill a),
    onCoefficients_map_toLin' _ (kill b), map_sub, map_add]

end QuadraticData

end Resolution
