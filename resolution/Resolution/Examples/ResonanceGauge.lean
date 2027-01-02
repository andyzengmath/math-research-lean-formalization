module

public import Resolution.Euler.Derivative
public import Resolution.Examples.Resonance
import Resolution.Euler.TaylorParts

/-!
# Gauge matrices for the resonance example

Let `Y₁ = x Z₁`, `Y₂ = y Z₁` and `Y₃ = q Z₂` be the fields of Example 3.6 of the paper
(`Resolution.Examples.Resonance`), where `q = x² + y²`. They are homogeneous of the weights `1`, `1`
and `2`. Let `E` be the radial Euler field, `W` the diagonal matrix of the weights, and `N` the
matrix with the third row `(η y, -η x, 0)`, where `η` is a function of the parameter. This file
proves the text after this example. It treats two changes of the generators by matrices that are the
identity on the zero section. The function `η`, and the function `κ` below, are arbitrary. The
formulas with derivatives hold at the points over which these functions are differentiable, and the
statements on smooth matrices and on generated modules assume that they are smooth near the given
parameter.

**A presentation that is not homogeneous.** Let `P = 1 + (x² + η q²) E₃₁` and `X = P Y`.

* The determinant of `P` is `1`, and `[E, X] = C X` with the matrix `C = (E(P) + P (W + N)) P⁻¹`,
  which is equal to `W` on the zero section (`resonanceGauge_presentation`). Explicitly, `C` is
  equal to `W + N + (x² + 3 η q²) E₃₁` (`resonanceGaugeCoefficient_eq`). So the fields `X` satisfy
  the hypotheses of the theorem on prescribed weights (`resonanceGauge_prescribed`).
* The fields `X` generate the same module as the fields `Y` (`generated_resonanceGaugeField`). But
  they are not homogeneous: if `η` is differentiable at `s`, there is no real number `w` such that
  `[E, X₃] = w X₃` near the point `(s, 0)` (`resonanceGaugeField_not_homogeneous`).
* The matrix `P⁻¹` gives back the homogeneous fields `Y`, but it transforms the coefficient matrix
  `C` to `W + N` and not to `W` (`resonanceGauge_inverse`). No smooth matrix that is the identity on
  the zero section transforms `C` to `W`, unless `η` vanishes near the given parameter
  (`resonanceGauge_no_gauge`).

**Homogeneous generators are not unique.** Let `H = 1 + κ y E₃₁`, where `κ` is a function of the
parameter.

* The matrix `H` satisfies `E(H) + H W = W H`. The fields `H Y` are again homogeneous of the weights
  `1`, `1` and `2`, and the third one is `Y₃ + κ y Y₁` (`resonanceShear_homogeneousList`). They
  generate the same module (`generated_resonanceShearField`), and for different germs `κ` they are
  different (`resonanceShearField_eventuallyEq_iff`).
* So the normalized fields in the theorem on prescribed weights depend on the gauge: every list
  `H Y` is obtained from the fields `X` by a smooth matrix that is the identity on the zero section
  (`resonance_exists_gauge`). For equal weights this cannot happen, see
  `Resolution.Euler.TaylorParts`.

The general formula for the coefficient matrix after a change of the generators is
`lieBracket_euler_gauge` in `Resolution.Euler.Derivative`. As in the file on the example, the
coordinates `x`, `y`, `u`, `v` have the numbers `0`, `1`, `2`, `3`, the fields `Y₁`, `Y₂`, `Y₃` have
the numbers `0`, `1`, `2`, and in the code `E` is the space of the parameters.
-/

@[expose] public section

noncomputable section

open Filter Topology VectorField
open scoped ContDiff Matrix

namespace Resolution

/-! ### The matrix `P` and the fields `X = P Y` -/

/-- The matrix `P = 1 + (x² + η q²) E₃₁`, where `q = x² + y²` and `η` is a function of the
parameter. -/
def resonanceGauge {E : Type} (η : E → ℝ) (x : E × Coord 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; x.2 0 ^ 2 + η x.1 * (x.2 0 ^ 2 + x.2 1 ^ 2) ^ 2, 0, 1]

section Algebra

variable {E : Type}

/-- The matrix `P` is the identity on the zero section. -/
theorem resonanceGauge_zero (η : E → ℝ) (s : E) : resonanceGauge η (s, 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [resonanceGauge]

/-- The determinant of `P` is one. -/
theorem det_resonanceGauge (η : E → ℝ) (x : E × Coord 4) : (resonanceGauge η x).det = 1 := by
  simp [resonanceGauge, Matrix.det_fin_three]

/-- The matrix `P` is invertible. -/
private theorem isUnit_det_resonanceGauge (η : E → ℝ) (x : E × Coord 4) :
    IsUnit (resonanceGauge η x).det := by
  rw [det_resonanceGauge]
  exact isUnit_one

/-- The inverse of `P` is `1 - (x² + η q²) E₃₁`. -/
theorem inv_resonanceGauge (η : E → ℝ) (x : E × Coord 4) :
    (resonanceGauge η x)⁻¹ =
      !![1, 0, 0; 0, 1, 0; -(x.2 0 ^ 2 + η x.1 * (x.2 0 ^ 2 + x.2 1 ^ 2) ^ 2), 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [resonanceGauge, Matrix.mul_apply, Fin.sum_univ_three]

/-- The entries of the matrix `W + N`. -/
private theorem resonanceWeightMatrix_add (η : E → ℝ) (x : E × Coord 4) :
    resonanceWeightMatrix + resonanceDefect η x =
      !![1, 0, 0; 0, 1, 0; η x.1 * x.2 1, -(η x.1 * x.2 0), 2] := by
  ext i j
  rw [Matrix.add_apply, resonanceWeightMatrix, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [resonanceDefect, resonanceWeight]

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fields `X = P Y`. -/
def resonanceGaugeField (η : E → ℝ) (i : Fin 3) (x : E × Coord 4) : E × Coord 4 :=
  ∑ j, resonanceGauge η x i j • resonanceField j x

/-- The matrix `C = (E(P) + P (W + N)) P⁻¹`. -/
def resonanceGaugeCoefficient (η : E → ℝ) (x : E × Coord 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  (eulerDerivative (resonanceGauge η) x +
    resonanceGauge η x * (resonanceWeightMatrix + resonanceDefect η x)) * (resonanceGauge η x)⁻¹

/-- The function `x² + η q²` is differentiable where `η` is differentiable. -/
private theorem resonanceGauge_differentiableAt_entry {η : E → ℝ} {x : E × Coord 4}
    (hη : DifferentiableAt ℝ η x.1) : DifferentiableAt ℝ (fun z : E × Coord 4 ↦
      z.2 0 ^ 2 + η z.1 * (z.2 0 ^ 2 + z.2 1 ^ 2) ^ 2) x := by
  have dη : DifferentiableAt ℝ (fun z : E × Coord 4 ↦ η z.1) x :=
    DifferentiableAt.comp x hη differentiableAt_fst
  fun_prop

/-- The derivative of the function `x² + η q²` along the Euler field. -/
private theorem resonanceGauge_fderiv {η : E → ℝ} {x : E × Coord 4}
    (hη : DifferentiableAt ℝ η x.1) :
    fderiv ℝ (fun z : E × Coord 4 ↦ z.2 0 ^ 2 + η z.1 * (z.2 0 ^ 2 + z.2 1 ^ 2) ^ 2) x (euler x) =
      2 * x.2 0 ^ 2 + 4 * (η x.1 * (x.2 0 ^ 2 + x.2 1 ^ 2) ^ 2) := by
  have dx (i : Fin 4) : HasFDerivAt (fun z : E × Coord 4 ↦ z.2 i) _ x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ E (Coord 4))).hasFDerivAt
  have h := ((dx 0).pow 2).add ((hη.hasFDerivAt.comp x hasFDerivAt_fst).mul
    ((((dx 0).pow 2).add ((dx 1).pow 2)).pow 2))
  refine (DFunLike.congr_fun h.fderiv (euler x)).trans ?_
  simp [euler]
  ring

/-- The matrix `P` is differentiable where `η` is differentiable. -/
theorem differentiableAt_resonanceGauge {η : E → ℝ} {x : E × Coord 4}
    (hη : DifferentiableAt ℝ η x.1) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z ↦ resonanceGauge η z i j) x := by
  have const (r : ℝ) : DifferentiableAt ℝ (fun _ : E × Coord 4 ↦ r) x := differentiableAt_const r
  fin_cases i <;> fin_cases j
  exacts [const 1, const 0, const 0, const 0, const 1, const 0,
    resonanceGauge_differentiableAt_entry hη, const 0, const 1]

/-- The coordinates of the normal space are smooth. -/
private theorem resonanceGauge_smoothNear (i : Fin 4) (p : E × Coord 4) :
    SmoothNear (fun z : E × Coord 4 ↦ z.2 i) p :=
  .of_contDiff (contDiff_pi.mp contDiff_snd i)

/-- A smooth function of the parameter is smooth on the tube. -/
private theorem resonanceGauge_smoothNear_fst {η : E → ℝ} {p : E × Coord 4}
    (hη : SmoothNear η p.1) : SmoothNear (fun z : E × Coord 4 ↦ η z.1) p :=
  SmoothNear.comp (q := Prod.fst) hη (.of_contDiff contDiff_fst)

/-- The matrix `P` is smooth where `η` is smooth. -/
theorem smoothMatrix_resonanceGauge {η : E → ℝ} {p : E × Coord 4} (hη : SmoothNear η p.1) :
    SmoothMatrix (resonanceGauge η) p := by
  have x (i : Fin 4) := (resonanceGauge_smoothNear i p).mul (resonanceGauge_smoothNear i p)
  have q := (x 0).add (x 1)
  have entry : SmoothNear (fun z ↦ resonanceGauge η z 2 0) p :=
    ((x 0).add ((resonanceGauge_smoothNear_fst hη).mul (q.mul q))).congr
      (.of_forall fun z ↦ by simp [resonanceGauge]; ring)
  intro i j
  fin_cases i <;> fin_cases j
  exacts [.const 1, .const 0, .const 0, .const 0, .const 1, .const 0, entry, .const 0, .const 1]

/-- The matrix `P⁻¹` is smooth where `η` is smooth. -/
private theorem smoothMatrix_inv_resonanceGauge {η : E → ℝ} {p : E × Coord 4}
    (hη : SmoothNear η p.1) : SmoothMatrix (fun x ↦ (resonanceGauge η x)⁻¹) p :=
  (smoothMatrix_resonanceGauge hη).inv (isUnit_det_resonanceGauge η p).ne_zero

/-- The matrix `C` is smooth where `η` is smooth. -/
theorem smoothMatrix_resonanceGaugeCoefficient {η : E → ℝ} {p : E × Coord 4}
    (hη : SmoothNear η p.1) : SmoothMatrix (resonanceGaugeCoefficient η) p := by
  have sP := smoothMatrix_resonanceGauge hη
  have derivative : SmoothMatrix (eulerDerivative (resonanceGauge η)) p := fun i j ↦
    (sP i j).fderiv_euler
  have defect : SmoothMatrix (resonanceDefect η) p := by
    have x (i : Fin 4) := (resonanceGauge_smoothNear_fst hη).mul (resonanceGauge_smoothNear i p)
    intro i j
    fin_cases i <;> fin_cases j
    exacts [.const 0, .const 0, .const 0, .const 0, .const 0, .const 0, x 1, (x 0).neg, .const 0]
  exact (derivative.add (sP.mul ((SmoothMatrix.const _).add defect))).mul
    (smoothMatrix_inv_resonanceGauge hη)

/-- The derivative of `P` along the Euler field is `E(P) = (2 x² + 4 η q²) E₃₁`, at all points over
which `η` is differentiable. -/
theorem eulerDerivative_resonanceGauge {η : E → ℝ} {x : E × Coord 4}
    (hη : DifferentiableAt ℝ η x.1) :
    eulerDerivative (resonanceGauge η) x =
      !![0, 0, 0; 0, 0, 0; 2 * x.2 0 ^ 2 + 4 * (η x.1 * (x.2 0 ^ 2 + x.2 1 ^ 2) ^ 2), 0, 0] := by
  have h := resonanceGauge_fderiv hη
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eulerDerivative, resonanceGauge, h]

/-- The matrix `C = (E(P) + P (W + N)) P⁻¹` is equal to `W + N + (x² + 3 η q²) E₃₁`, at all points
over which `η` is differentiable. -/
theorem resonanceGaugeCoefficient_eq {η : E → ℝ} {x : E × Coord 4}
    (hη : DifferentiableAt ℝ η x.1) :
    resonanceGaugeCoefficient η x = resonanceWeightMatrix + resonanceDefect η x +
      Matrix.single 2 0 (x.2 0 ^ 2 + 3 * (η x.1 * (x.2 0 ^ 2 + x.2 1 ^ 2) ^ 2)) := by
  rw [resonanceGaugeCoefficient, eulerDerivative_resonanceGauge hη, inv_resonanceGauge,
    resonanceWeightMatrix_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resonanceGauge, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- **A presentation that is not homogeneous** (the first part of the text after Example 3.6). Let
`η` be a function of the parameter, `P = 1 + (x² + η q²) E₃₁` and `X = P Y`. Then

* the matrix `P` is the identity on the zero section, and its determinant is `1`;
* `[E, Xᵢ] = ∑ⱼ Cᵢⱼ Xⱼ` with the matrix `C = (E(P) + P (W + N)) P⁻¹`, at all points over which `η`
  is differentiable;
* the matrix `C` is equal to `W` on the zero section. -/
theorem resonanceGauge_presentation (η : E → ℝ) :
    (∀ s, resonanceGauge η (s, 0) = 1) ∧ (∀ x, (resonanceGauge η x).det = 1) ∧
      (∀ x : E × Coord 4, DifferentiableAt ℝ η x.1 → ∀ i,
        lieBracket ℝ euler (resonanceGaugeField η i) x =
          ∑ j, resonanceGaugeCoefficient η x i j • resonanceGaugeField η j x) ∧
      ∀ s, resonanceGaugeCoefficient η (s, 0) = resonanceWeightMatrix := by
  refine ⟨resonanceGauge_zero η, det_resonanceGauge η, fun x hη i ↦ ?_, fun s ↦ ?_⟩
  · refine lieBracket_euler_gauge (fun i ↦
      (smoothNear_resonanceField i x).differentiableAt)
      (differentiableAt_resonanceGauge hη) (isUnit_det_resonanceGauge η x) (fun i ↦ ?_) i
    rw [lieBracket_euler_resonanceField_defect η]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    simp [resonanceWeightMatrix, Matrix.diagonal_apply]
  · have zero : resonanceDefect η (s, 0) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [resonanceDefect]
    rw [resonanceGaugeCoefficient, eulerDerivative_zero, resonanceGauge_zero, zero]
    simp

/-- Let `η` be smooth near `s₀`. Then the fields `X` satisfy the hypotheses of the theorem on
prescribed weights (Corollary 3.5, `prescribed_euler_weights`) near the point `(s₀, 0)`, with the
weights `1`, `1`, `2` and the matrix `C - W`: the fields and this matrix are smooth, the matrix
vanishes on the zero section, and `[E, Xᵢ] = wᵢ Xᵢ + ∑ⱼ (C - W)ᵢⱼ Xⱼ`. -/
theorem resonanceGauge_prescribed {η : E → ℝ} {s₀ : E} (hη : SmoothNear η s₀) :
    (∀ i, SmoothNear (resonanceGaugeField η i) (s₀, 0)) ∧
      SmoothMatrix (fun x ↦ resonanceGaugeCoefficient η x - resonanceWeightMatrix) (s₀, 0) ∧
      (∀ s, resonanceGaugeCoefficient η (s, 0) - resonanceWeightMatrix = 0) ∧
      ∀ᶠ x in 𝓝 (s₀, (0 : Coord 4)), ∀ i, lieBracket ℝ euler (resonanceGaugeField η i) x =
        (resonanceWeight i : ℝ) • resonanceGaugeField η i x +
          ∑ j, (resonanceGaugeCoefficient η x - resonanceWeightMatrix) i j •
            resonanceGaugeField η j x := by
  have near : ∀ᶠ x in 𝓝 (s₀, (0 : Coord 4)), DifferentiableAt ℝ η x.1 :=
    (continuous_fst.tendsto (s₀, (0 : Coord 4))).eventually
      (hη.mono fun s hs ↦ hs.differentiableAt (by simp))
  have sP := smoothMatrix_resonanceGauge (p := (s₀, (0 : Coord 4))) hη
  refine ⟨fun i ↦ .sum fun j _ ↦ (sP i j).smul (smoothNear_resonanceField j _),
    (smoothMatrix_resonanceGaugeCoefficient hη).sub (SmoothMatrix.const _), fun s ↦ ?_, ?_⟩
  · rw [(resonanceGauge_presentation η).2.2.2, sub_self]
  · filter_upwards [near] with x hx i
    rw [(resonanceGauge_presentation η).2.2.1 x hx]
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    simp [resonanceWeightMatrix, Matrix.diagonal_apply]

/-- **The inverse gauge** gives back the homogeneous fields: `P⁻¹ X = Y`. But it transforms the
coefficient matrix `C` of the fields `X` to `W + N`, which means
`E(P⁻¹) + P⁻¹ C = (W + N) P⁻¹`, at all points over which `η` is differentiable. -/
theorem resonanceGauge_inverse {η : E → ℝ} {x : E × Coord 4} (hη : DifferentiableAt ℝ η x.1) :
    (∀ i, ∑ j, (resonanceGauge η x)⁻¹ i j • resonanceGaugeField η j x = resonanceField i x) ∧
      eulerDerivative (fun z ↦ (resonanceGauge η z)⁻¹) x +
          (resonanceGauge η x)⁻¹ * resonanceGaugeCoefficient η x =
        (resonanceWeightMatrix + resonanceDefect η x) * (resonanceGauge η x)⁻¹ := by
  have unit := isUnit_det_resonanceGauge η x
  constructor
  · exact fun i ↦ (eq_sum_inv_smul unit.ne_zero (fun j ↦ resonanceField j x) i).symm
  · have deriv_eq : eulerDerivative (fun z ↦ (resonanceGauge η z)⁻¹) x =
        -eulerDerivative (resonanceGauge η) x := by
      have h := resonanceGauge_fderiv hη
      rw [eulerDerivative_resonanceGauge hη]
      ext i j
      simp only [eulerDerivative, inv_resonanceGauge, Matrix.of_apply, Matrix.neg_apply]
      fin_cases i <;> fin_cases j <;> simp [h, -neg_add_rev]
    have product : (resonanceGauge η x)⁻¹ * eulerDerivative (resonanceGauge η) x *
        (resonanceGauge η x)⁻¹ = eulerDerivative (resonanceGauge η) x := by
      rw [eulerDerivative_resonanceGauge hη, inv_resonanceGauge]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [deriv_eq, resonanceGaugeCoefficient, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
      product, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit, Matrix.one_mul,
      neg_add_cancel_left]

/-- **No gauge transforms `C` to `W`.** Let `η` be smooth near `s₀`, and let `G` be a smooth matrix
near `(s₀, 0)` that is the identity on the zero section and transforms the coefficient matrix `C` of
the fields `X` to `W`, which means `E(G) + G C = W G`. Then `η` vanishes near `s₀`. -/
theorem resonanceGauge_no_gauge {η : E → ℝ} {s₀ : E} (hη : SmoothNear η s₀)
    {G : E × Coord 4 → Matrix (Fin 3) (Fin 3) ℝ} (sG : SmoothMatrix G (s₀, 0))
    (one : ∀ᶠ s in 𝓝 s₀, G (s, 0) = 1)
    (gauge : ∀ᶠ x in 𝓝 (s₀, (0 : Coord 4)),
      eulerDerivative G x + G x * resonanceGaugeCoefficient η x = resonanceWeightMatrix * G x) :
    ∀ᶠ s in 𝓝 s₀, η s = 0 := by
  have sP : SmoothMatrix (resonanceGauge η) (s₀, (0 : Coord 4)) := smoothMatrix_resonanceGauge hη
  refine resonance_no_gauge (G := fun z ↦ G z * resonanceGauge η z) (sG.mul sP) ?_ ?_
  · filter_upwards [one] with s hs
    rw [hs, resonanceGauge_zero, Matrix.one_mul]
  · filter_upwards [gauge, sG.eventually, sP.eventually] with x hx sGx sPx
    have cancel : resonanceGaugeCoefficient η x * resonanceGauge η x =
        eulerDerivative (resonanceGauge η) x +
          resonanceGauge η x * (resonanceWeightMatrix + resonanceDefect η x) := by
      rw [resonanceGaugeCoefficient, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_det_resonanceGauge η x), Matrix.mul_one]
    rw [eulerDerivative_mul (fun i j ↦ (sGx i j).differentiableAt)
      fun i j ↦ (sPx i j).differentiableAt, ← Matrix.mul_assoc, ← hx,
      Matrix.add_mul, Matrix.mul_assoc (G x) (resonanceGaugeCoefficient η x), cancel,
      Matrix.mul_add (G x), Matrix.mul_assoc (G x), add_assoc]

/-- The fields `X` generate the same module as the fields `Y` at every point over which `η` is
smooth. -/
theorem generated_resonanceGaugeField {η : E → ℝ} {p : E × Coord 4} (hη : SmoothNear η p.1) :
    generated (resonanceGaugeField η) p = generated resonanceField p :=
  (eventually_generated_eq (smoothMatrix_resonanceGauge hη)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_resonanceGauge η p))
    (.of_forall fun _ _ ↦ rfl)).self_of_nhds.symm

/-- **The fields `X` are not homogeneous.** The third one is `X₃ = Y₃ + (x² + η q²) Y₁`. If `η` is
differentiable at `s`, there is no real number `w` such that `[E, X₃] = w X₃` near the point
`(s, 0)` of the zero section. -/
theorem resonanceGaugeField_not_homogeneous {η : E → ℝ} {s : E} (hη : DifferentiableAt ℝ η s)
    (w : ℝ) :
    ¬ ∀ᶠ x in 𝓝 (s, (0 : Coord 4)),
      lieBracket ℝ euler (resonanceGaugeField η 2) x = w • resonanceGaugeField η 2 x := by
  intro h
  -- the points with the coordinates `x = u = t` and `y = v = 0`
  have line : Tendsto (fun t : ℝ ↦ (s, (![t, 0, t, 0] : Coord 4))) (𝓝 0) (𝓝 (s, 0)) := by
    have cont : Continuous fun t : ℝ ↦ (s, (![t, 0, t, 0] : Coord 4)) := by fun_prop
    exact cont.tendsto' 0 (s, 0) (by simp)
  have eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 1 + 3 * (η s * t ^ 2) = 0 := by
    filter_upwards [(line.eventually h).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht ne
    have ne : t ≠ 0 := ne
    rw [(resonanceGauge_presentation η).2.2.1 (s, ![t, 0, t, 0]) hη 2,
      resonanceGaugeCoefficient_eq (x := (s, ![t, 0, t, 0])) hη] at ht
    have second := congrFun (congrArg Prod.snd ht) 1
    have fourth := congrFun (congrArg Prod.snd ht) 3
    simp [resonanceWeightMatrix_add, resonanceGaugeField, resonanceGauge, resonanceField,
      firstRotation, secondRotation, Fin.sum_univ_three] at second fourth
    obtain rfl : 2 = w := fourth.resolve_right ne
    have product : t ^ 4 * (1 + 3 * (η s * t ^ 2)) = 0 := by linear_combination second
    exact (mul_eq_zero.mp product).resolve_left (pow_ne_zero 4 ne)
  have limit : Tendsto (fun t : ℝ ↦ 1 + 3 * (η s * t ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    have cont : Continuous fun t : ℝ ↦ 1 + 3 * (η s * t ^ 2) := by fun_prop
    exact (cont.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h₁, h₂⟩ := (eq.and (limit.eventually_ne one_ne_zero)).exists
  exact h₂ h₁

/-! ### The matrix `H` and the fields `H Y` -/

/-- The fields `H Y`, where `H = 1 + κ y E₃₁` and `κ` is a function of the parameter. -/
def resonanceShearField (κ : E → ℝ) (i : Fin 3) (x : E × Coord 4) : E × Coord 4 :=
  ∑ j, resonanceShear κ x i j • resonanceField j x

/-- The first two fields of the list `H Y` are `Y₁` and `Y₂`, and the third one is `Y₃ + κ y Y₁`. -/
theorem resonanceShearField_eq (κ : E → ℝ) (x : E × Coord 4) :
    resonanceShearField κ 0 x = resonanceField 0 x ∧
      resonanceShearField κ 1 x = resonanceField 1 x ∧
      resonanceShearField κ 2 x = resonanceField 2 x + (κ x.1 * x.2 1) • resonanceField 0 x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [resonanceShearField, resonanceShear, Fin.sum_univ_three, add_comm]

/-- The fields `H Y` are homogeneous of the weights `1`, `1` and `2`. -/
theorem homogeneousField_resonanceShearField (κ : E → ℝ) (i : Fin 3) :
    HomogeneousField (resonanceWeight i) (resonanceShearField κ i) := by
  have third : HomogeneousField 2 (resonanceShearField κ 2) := by
    intro s y t
    simp only [(resonanceShearField_eq κ _).2.2]
    -- on the fibre over `s` the function `κ` is constant
    exact (resonanceShear_gauge (κ := fun _ ↦ κ s) s (s, 0) (differentiableAt_const _)).2.2.2 s y t
  fin_cases i
  · have same : resonanceShearField κ 0 = resonanceField (E := E) 0 :=
      _root_.funext fun x ↦ (resonanceShearField_eq κ x).1
    exact same ▸ homogeneousField_resonanceField 0
  · have same : resonanceShearField κ 1 = resonanceField (E := E) 1 :=
      _root_.funext fun x ↦ (resonanceShearField_eq κ x).2.1
    exact same ▸ homogeneousField_resonanceField 1
  · exact third

/-- **Another homogeneous list of generators** (the second part of the text after Example 3.6). Let
`κ` be a function of the parameter and `H = 1 + κ y E₃₁`. Then

* the matrix `H` is the identity on the zero section, and its determinant is `1`;
* `E(H) + H W = W H` at all points over which `κ` is differentiable;
* the fields `H Y` are homogeneous of the weights `1`, `1` and `2`;
* the first two of them are `Y₁` and `Y₂`, and the third one is `Y₃ + κ y Y₁`. -/
theorem resonanceShear_homogeneousList (κ : E → ℝ) :
    (∀ s, resonanceShear κ (s, 0) = 1) ∧ (∀ x, (resonanceShear κ x).det = 1) ∧
      (∀ x : E × Coord 4, DifferentiableAt ℝ κ x.1 →
        eulerDerivative (resonanceShear κ) x + resonanceShear κ x * resonanceWeightMatrix =
          resonanceWeightMatrix * resonanceShear κ x) ∧
      (∀ i, HomogeneousField (resonanceWeight i) (resonanceShearField κ i)) ∧
      ∀ x, resonanceShearField κ 0 x = resonanceField 0 x ∧
        resonanceShearField κ 1 x = resonanceField 1 x ∧
        resonanceShearField κ 2 x = resonanceField 2 x + (κ x.1 * x.2 1) • resonanceField 0 x := by
  refine ⟨fun s ↦ ?_, fun x ↦ ?_, fun x hκ ↦ (resonanceShear_gauge x.1 x hκ).2.1,
    homogeneousField_resonanceShearField κ, resonanceShearField_eq κ⟩
  · exact (resonanceShear_gauge (κ := fun _ ↦ κ s) s (s, 0) (differentiableAt_const _)).1
  · simp [resonanceShear, Matrix.det_fin_three]

/-- The matrix `H` is smooth where `κ` is smooth. -/
theorem smoothMatrix_resonanceShear {κ : E → ℝ} {p : E × Coord 4} (hκ : SmoothNear κ p.1) :
    SmoothMatrix (resonanceShear κ) p := by
  have entry : SmoothNear (fun z ↦ resonanceShear κ z 2 0) p :=
    (resonanceGauge_smoothNear_fst hκ).mul (resonanceGauge_smoothNear 1 p)
  intro i j
  fin_cases i <;> fin_cases j
  exacts [.const 1, .const 0, .const 0, .const 0, .const 1, .const 0, entry, .const 0, .const 1]

/-- The fields `H Y` generate the same module as the fields `Y` at every point over which `κ` is
smooth. -/
theorem generated_resonanceShearField {κ : E → ℝ} {p : E × Coord 4} (hκ : SmoothNear κ p.1) :
    generated (resonanceShearField κ) p = generated resonanceField p := by
  have unit : IsUnit (resonanceShear κ p) := by
    rw [Matrix.isUnit_iff_isUnit_det, (resonanceShear_homogeneousList κ).2.1]
    exact isUnit_one
  exact (eventually_generated_eq (smoothMatrix_resonanceShear hκ) unit
    (.of_forall fun _ _ ↦ rfl)).self_of_nhds.symm

/-- **The homogeneous generators are not unique.** The third fields `Y₃ + κ y Y₁` and `Y₃ + κ' y Y₁`
of two lists `H Y` agree near the point `(s₀, 0)` if and only if `κ` and `κ'` agree near `s₀`. In
particular, `Y₃ + κ y Y₁` is different from `Y₃` if the germ of `κ` at `s₀` is not zero. -/
theorem resonanceShearField_eventuallyEq_iff {κ κ' : E → ℝ} {s₀ : E} :
    resonanceShearField κ 2 =ᶠ[𝓝 (s₀, 0)] resonanceShearField κ' 2 ↔ κ =ᶠ[𝓝 s₀] κ' := by
  constructor
  · intro h
    obtain ⟨U, hU, W, hW, sub⟩ := mem_nhds_prod_iff.mp h
    -- a point with the coordinates `x = y = t ≠ 0` and `u = v = 0`
    have line : Tendsto (fun t : ℝ ↦ (![t, t, 0, 0] : Coord 4)) (𝓝[≠] 0) (𝓝 0) := by
      have cont : Continuous fun t : ℝ ↦ (![t, t, 0, 0] : Coord 4) := by fun_prop
      exact (cont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ne⟩ := ((line.eventually hW).and self_mem_nhdsWithin).exists
    have ne : t ≠ 0 := ne
    filter_upwards [hU] with s hs
    have eq : resonanceShearField κ 2 (s, ![t, t, 0, 0]) =
        resonanceShearField κ' 2 (s, ![t, t, 0, 0]) := sub (Set.mk_mem_prod hs ht)
    rw [(resonanceShearField_eq κ _).2.2, (resonanceShearField_eq κ' _).2.2] at eq
    have second := congrFun (congrArg Prod.snd eq) 1
    simpa [resonanceField, firstRotation, secondRotation, ne] using second
  · intro h
    filter_upwards [(continuous_fst.tendsto (s₀, (0 : Coord 4))).eventually h] with x hx
    rw [(resonanceShearField_eq κ x).2.2, (resonanceShearField_eq κ' x).2.2, hx]

/-- **For different weights the normalized fields depend on the gauge.** Let `η` and `κ` be
functions of the parameter that are smooth near `s₀`. The fields `X` satisfy the hypotheses of the
theorem on prescribed weights with the weights `1`, `1`, `2` (`resonanceGauge_prescribed`), and for
every `κ` the matrix `G = H P⁻¹` is as in the conclusion of this theorem: it is smooth and
invertible, it is the identity on the zero section, and the fields `∑ⱼ Gᵢⱼ Xⱼ` are the homogeneous
fields `H Y` of the weights `1`, `1`, `2`. They are different for different germs `κ`
(`resonanceShearField_eventuallyEq_iff`). For equal weights the normalized fields do not depend on
the gauge (`eventually_sum_smul_eq_sum_smul`). -/
theorem resonance_exists_gauge {η κ : E → ℝ} {s₀ : E} (hη : SmoothNear η s₀)
    (hκ : SmoothNear κ s₀) :
    ∃ G : E × Coord 4 → Matrix (Fin 3) (Fin 3) ℝ, SmoothMatrix G (s₀, 0) ∧
      (∀ s, G (s, 0) = 1) ∧ (∀ x, (G x).det = 1) ∧
      ∀ i x, ∑ j, G x i j • resonanceGaugeField η j x = resonanceShearField κ i x := by
  have inverse := smoothMatrix_inv_resonanceGauge (p := (s₀, (0 : Coord 4))) hη
  have sH := smoothMatrix_resonanceShear (p := (s₀, (0 : Coord 4))) hκ
  obtain ⟨zero, det, -⟩ := resonanceShear_homogeneousList κ
  refine ⟨fun x ↦ resonanceShear κ x * (resonanceGauge η x)⁻¹, sH.mul inverse, fun s ↦ ?_,
    fun x ↦ ?_, fun i x ↦ ?_⟩
  · change resonanceShear κ (s, 0) * (resonanceGauge η (s, 0))⁻¹ = 1
    rw [zero, resonanceGauge_zero, inv_one, Matrix.one_mul]
  · rw [Matrix.det_mul, det, Matrix.det_nonsing_inv, det_resonanceGauge, Ring.inverse_one, mul_one]
  · simp only [resonanceGaugeField, resonanceShearField, sum_smul_sum_smul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_det_resonanceGauge η x), Matrix.mul_one]

end Resolution
