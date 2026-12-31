module

public import GlobalResolutions.FrameFiber

@[expose] public section

/-!
# Frame coordinates on a tensor fiber

A factorization of the evaluated projection by mutually inverse frame
maps on its image gives standard coordinates on the fiber.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    {i : M →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] M}

/-- The coordinate map applies the frame rows to the evaluated ambient section. -/
theorem fiber_coordinates [Algebra A ℝ] {d : ℕ} (h : r.comp i = LinearMap.id)
    {C : Matrix (Fin n) (Fin d) ℝ} {D : Matrix (Fin d) (Fin n) ℝ}
    (hCD : C * D = (algebraMap A ℝ).mapMatrix (projection i r)) (hDC : D * C = 1) :
    ∃ e : (ℝ ⊗[A] M) ≃ₗ[ℝ] (Fin d → ℝ),
      ∀ v, e (1 ⊗ₜ[A] v) = D.mulVec (algebraMap A ℝ ∘ i v) := by
  obtain ⟨I, R, hRI, hIR, hI⟩ := fiber_split h
  rw [← hCD, Matrix.toLin'_apply', Matrix.mulVecLin_mul] at hIR
  have hDC' : D.mulVecLin.comp C.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hDC, Matrix.mulVecLin_one]
  refine ⟨LinearEquiv.ofLinearMap (D.mulVecLin.comp I) (R.comp C.mulVecLin) ?_ ?_, ?_⟩
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ R I, hIR,
      LinearMap.comp_assoc, hDC', LinearMap.comp_id, hDC']
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ D.mulVecLin C.mulVecLin, ← hIR,
      LinearMap.comp_assoc, hRI, LinearMap.comp_id, hRI]
  · intro v
    rw [LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply, hI, Matrix.mulVecLin_apply]

/-- Inverse coordinates are a linear combination of the evaluated global
generators, with the entries of the frame columns as coefficients. -/
theorem fiber_coordinates_symm [Algebra A ℝ] {d : ℕ}
    {C : Matrix (Fin n) (Fin d) ℝ} {D : Matrix (Fin d) (Fin n) ℝ}
    {e : (ℝ ⊗[A] M) ≃ₗ[ℝ] (Fin d → ℝ)}
    (hCD : C * D = (algebraMap A ℝ).mapMatrix (projection i r)) (hDC : D * C = 1)
    (he : ∀ v, e (1 ⊗ₜ[A] v) = D.mulVec (algebraMap A ℝ ∘ i v)) (w : Fin d → ℝ) :
    e.symm w = ∑ k, (C.mulVec w k) ⊗ₜ[A] r (Pi.single k 1) := by
  have gen (k : Fin n) (t : ℝ) :
      e (t ⊗ₜ[A] r (Pi.single k 1)) = t • D.col k := by
    have col : algebraMap A ℝ ∘ i (r (Pi.single k 1)) = (C * D).col k := by
      rw [hCD]
      rfl
    have ht (v : M) : t ⊗ₜ[A] v = t • ((1 : ℝ) ⊗ₜ[A] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, he, col, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hDC, Matrix.one_mul, Matrix.mulVec_single_one]
  apply e.injective
  rw [e.apply_symm_apply, map_sum]
  simp_rw [gen]
  have hw : D.mulVec (C.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, hDC, Matrix.one_mulVec]
  refine hw.symm.trans ?_
  funext j
  simp [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
