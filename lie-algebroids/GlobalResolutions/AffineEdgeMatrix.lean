module

public import GlobalResolutions.AffineEdgeLine

@[expose] public section

/-!
# Matrix equations on a closed segment

The matrix potential of a restricted affine form solves the ordinary
left equation. Uniqueness holds even among paths of arbitrary real
matrices, by differentiating the ratio with an invertible solution.
-/

open Set
open scoped Matrix Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Affine

private theorem line_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) (v : ℝ) : L v = v • L 1 := by
  simpa using L.map_smul v (1 : ℝ)

private theorem line_curl (S : Set ℝ) (a : OneForm ℝ) (z v w : ℝ) :
    curl S a z v w = 0 := by
  let B := fderivWithin ℝ a S z
  change B v w - B w v = 0
  rw [line_apply B v, line_apply B w]
  change v • B 1 w - w • B 1 v = 0
  rw [line_apply (B 1) w, line_apply (B 1) v, smul_comm, sub_self]

/-- Every pair of one-forms on the real line is flat. -/
theorem flat_line (S : Set ℝ) (a b : OneForm ℝ) : Flat S a b := by
  refine ⟨fun z _ => line_curl S a z, ?_⟩
  intro z _ v w
  rw [line_curl, wedge, line_apply (a z) v, line_apply (b z) w,
    line_apply (a z) w, line_apply (b z) v]
  simp only [smul_eq_mul]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set V} {a b : OneForm V} {g : V → PosAff}

/-- Restrict the right logarithmic derivative to any differentiable curve.
The velocity determines the left coefficient of the matrix ODE. -/
theorem HasLogDerivative.along (hg : HasLogDerivative S a b g)
    {γ : ℝ → V} {I : Set ℝ} {t : ℝ} {v : V} (hm : MapsTo γ I S)
    (ht : t ∈ I) (hd : HasDerivWithinAt γ v I t) :
    HasDerivWithinAt (fun s => (g (γ s)).matrix)
      (formMatrix a b (γ t) v * (g (γ t)).matrix) I t := by
  obtain ⟨D, hD, he⟩ := hg (γ t) (hm ht)
  rw [← he v, mul_assoc, ← PosAff.matrix_mul, inv_mul_cancel, PosAff.matrix_one, mul_one]
  exact hD.comp_hasDerivWithinAt t hd hm

private def matrixUnit (c : PosAff) : Mat₂ˣ where
  val := c.matrix
  inv := c⁻¹.matrix
  val_inv := by rw [← PosAff.matrix_mul, mul_inv_cancel, PosAff.matrix_one]
  inv_val := by rw [← PosAff.matrix_mul, inv_mul_cancel, PosAff.matrix_one]

private theorem inverse_deriv {f : ℝ → PosAff} {A : Mat₂} {t : ℝ} {I : Set ℝ}
    (hd : HasDerivWithinAt (fun s => (f s).matrix) (A * (f t).matrix) I t) :
    HasDerivWithinAt (fun s => (f s)⁻¹.matrix) (-((f t)⁻¹.matrix * A)) I t := by
  have d := (hasFDerivAt_ringInverse (𝕜 := ℝ) (matrixUnit (f t))).comp_hasDerivWithinAt t hd
  have he (s : ℝ) : Ring.inverse (f s).matrix = (f s)⁻¹.matrix :=
    Ring.inverse_unit (matrixUnit (f s))
  simp only [Function.comp_def, he] at d
  change HasDerivWithinAt _ (-((f t)⁻¹.matrix * (A * (f t).matrix) * (f t)⁻¹.matrix)) I t at d
  rw [mul_assoc, mul_assoc A, ← PosAff.matrix_mul, mul_inv_cancel, PosAff.matrix_one, mul_one] at d
  exact d

/-- Given one affine solution, any matrix solution with the same initial
matrix agrees on the entire closed interval. -/
theorem matrix_solution_unique {f : ℝ → PosAff} {P A : ℝ → Mat₂}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (f s).matrix)
      (A t * (f t).matrix) (Icc 0 1) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (A t * P t) (Icc 0 1) t)
    (hi : P 0 = (f 0).matrix) : EqOn P (fun t => (f t).matrix) (Icc 0 1) := by
  let H := fun s => (f s)⁻¹.matrix * P s
  have zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt H 0 (Icc 0 1) t := by
    have d := (inverse_deriv (hf t ht)).mul (hp t ht)
    rw [neg_mul, mul_assoc, neg_add_cancel] at d
    exact d
  intro t ht
  have h : H t = H 0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (zero s hs).differentiableWithinAt)
    (fun s hs => ((zero s hs).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc_zero_one _ hs)).trans (ContinuousLinearMap.toSpanSingleton_zero _)) ht (left_mem_Icc.mpr zero_le_one)
  dsimp only [H] at h
  rw [hi, ← PosAff.matrix_mul, inv_mul_cancel, PosAff.matrix_one] at h
  have e := congrArg ((f t).matrix * ·) h
  rw [← mul_assoc, ← PosAff.matrix_mul, mul_inv_cancel, PosAff.matrix_one, one_mul, mul_one] at e
  exact e

end GlobalResolutions.Affine
