module

public import Resolution.Quadratic.Maps

/-!
# Changes of the frame of the bundle

The differential, the anchor and the bracket of a quadratic form do not depend on the frame of the
bundle. In the paper this shows that the operations defined in local frames agree on overlaps, and
so define the dg Lie algebroid of Proposition 9.3 on the whole bundle. In this package the dg Lie
algebroid on the whole bundle is constructed from its restrictions to the fibres
(`exists_isBundleModel`), with the pull-back maps of `isMap_pullVector`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Resolution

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

/-- The matrix of the form in the old frame, computed from the matrix in the new frame. -/
private theorem transpose_mul_changeFrame_form_mul :
    gᵀ * (A.changeFrame hg const).form * g = A.form := by
  change gᵀ * (hᵀ * A.form * h) * g = A.form
  calc gᵀ * (hᵀ * A.form * h) * g = (h * g)ᵀ * A.form * (h * g) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A.form := by rw [hg, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- The change of the components of vectors is compatible with the data in the two frames. -/
theorem isMap_changeFrame : A.IsMap (A.changeFrame hg const) g.mulVecLin where
  map_coordinate := rfl
  map_form k l := by
    refine (congrFun₂ (A.transpose_mul_changeFrame_form_mul hg const) k l).symm.trans ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, Matrix.mul_assoc]
    rfl
  map_vertical k r := by
    rw [Matrix.mulVecLin_apply, changeFrame_field, field_apply]
    simp [Pi.single_apply]
  vertical_eq_zero i k j := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    change (∑ l, h l i • A.vertical l) (g j k) = 0
    simp [const]

/-- The anchor does not depend on the frame. -/
theorem changeFrame_anchor (a : ExteriorAlgebra R (Fin n → R)) :
    (A.changeFrame hg const).anchor (ExteriorAlgebra.map g.mulVecLin a) = A.anchor a := by
  rw [← exteriorHom_eq_map]
  exact Derivation.ext fun r ↦ (A.isMap_changeFrame hg const).map_anchor a r

/-- The differential does not depend on the frame. -/
theorem changeFrame_differential (a : ExteriorAlgebra R (Fin n → R)) :
    (A.changeFrame hg const).differential (ExteriorAlgebra.map g.mulVecLin a) =
      ExteriorAlgebra.map g.mulVecLin (A.differential a) := by
  simpa only [exteriorHom_eq_map] using (A.isMap_changeFrame hg const).map_differential a

/-- The bracket does not depend on the frame. -/
theorem changeFrame_bracket (a b : ExteriorAlgebra R (Fin n → R)) :
    (A.changeFrame hg const).bracket (ExteriorAlgebra.map g.mulVecLin a)
        (ExteriorAlgebra.map g.mulVecLin b) =
      ExteriorAlgebra.map g.mulVecLin (A.bracket a b) := by
  simpa only [exteriorHom_eq_map] using (A.isMap_changeFrame hg const).map_bracket a b

end QuadraticData

end Resolution
