module

public import Resolution.Basic
public import Submersion.Division.Parameterized
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Functions in polar coordinates with a flat radial factor

A smooth function of the radius, the parameter and the direction, multiplied by a flat function of
the radius and any negative power of the radius, extends smoothly by zero across the zero section.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff
open Submersion.Division (FlatAlong)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {c : ℕ}

/-- The Euclidean radius of a normal vector. -/
def radius (y : Coord c) : ℝ := Real.sqrt (∑ i, y i ^ 2)

theorem radius_eq_zero {y : Coord c} : radius y = 0 ↔ y = 0 := by
  rw [radius, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [funext_iff]

theorem radius_smul {t : ℝ} (ht : 0 ≤ t) (y : Coord c) : radius (t • y) = t * radius y := by
  simp only [radius, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

theorem continuous_radius : Continuous (radius (c := c)) := by
  unfold radius
  fun_prop

private theorem radius_nonneg (y : Coord c) : 0 ≤ radius y := Real.sqrt_nonneg _

/-- A nonzero normal vector divided by its radius has radius one. -/
theorem radius_inv_smul {y : Coord c} (hy : y ≠ 0) : radius ((radius y)⁻¹ • y) = 1 := by
  rw [radius_smul (inv_nonneg.mpr (radius_nonneg y)), inv_mul_cancel₀ (mt radius_eq_zero.mp hy)]

/-- Every coordinate is at most the radius in absolute value. -/
private theorem abs_le_radius (y : Coord c) (i : Fin c) : |y i| ≤ radius y :=
  Real.abs_le_sqrt <|
    Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)

/-- The radius is at most a constant times the maximum norm. -/
private theorem radius_le (y : Coord c) : radius y ≤ Real.sqrt c * ‖y‖ := by
  rw [radius, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt c.cast_nonneg]
  have le (i : Fin c) : y i ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq.mpr (by simpa using norm_le_pi_norm y i)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ le i

/-- The set of vectors of radius one is compact. -/
theorem isCompact_sphere : IsCompact {y : Coord c | radius y = 1} := by
  refine (isCompact_closedBall (0 : Coord c) 1).of_isClosed_subset
    (isClosed_eq continuous_radius continuous_const) fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i ↦ (abs_le_radius y i).trans_eq hy

/-! ### Flat functions of one variable -/

/-- The derivative of a function of one variable that is flat at the origin is flat there. -/
private theorem flat_deriv {ρ : ℝ → ℝ} (flat : FlatAlong {0} ρ) : FlatAlong {0} (deriv ρ) := by
  intro t ht j
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, flat t ht, norm_zero]

/-- A flat function of one variable divided by any power of the variable is quadratically small at
the origin. -/
private theorem flat_isBigO {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (flat : FlatAlong {0} ρ) (k : ℕ) :
    (fun t ↦ t⁻¹ ^ k * ρ t) =O[𝓝 0] fun t ↦ t ^ 2 := by
  obtain ⟨A, -, bound⟩ := Submersion.Division.compact_decay hρ flat 0 (k + 2) 1
  refine .of_bound A ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
  have le := bound t 0 rfl (mem_closedBall_zero_iff.mp ht) ht
  rw [norm_iteratedFDeriv_zero, dist_zero_right] at le
  rw [norm_mul, norm_pow, norm_pow, norm_inv]
  rcases eq_or_ne t 0 with rfl | ne
  · simp [flat.zero (x := 0) rfl]
  calc ‖t‖⁻¹ ^ k * ‖ρ t‖ ≤ ‖t‖⁻¹ ^ k * (A * ‖t‖ ^ (k + 2)) := by gcongr
    _ = A * ‖t‖ ^ 2 := by
      have : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ne
      rw [inv_pow, pow_add]
      field_simp

/-- The derivative of a smooth function of one variable divided by a power of the variable. -/
private theorem hasDerivAt_inv_pow_mul {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (k : ℕ) {t : ℝ}
    (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ t⁻¹ ^ k * ρ t)
      (-k * (t⁻¹ ^ (k + 1) * ρ t) + t⁻¹ ^ k * deriv ρ t) t := by
  have d := ((hasDerivAt_inv ht).fun_pow k).fun_mul (hρ.differentiable (by simp) t).hasDerivAt
  convert d using 2
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

/-! ### Products of a flat function of `r` and a smooth function of `p`

Let `r` be a real function and `p` a map such that, where `r` does not vanish, the derivative of `r`
is a smooth function of `p`, and the derivative of `p` is `r⁻¹` times a smooth function of `p`. -/

section Flat

variable {D X V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : D → ℝ} {p : D → X} {L : X → D →L[ℝ] ℝ} {A : X → D →L[ℝ] X} {ρ : ℝ → ℝ} {H : X → V}

/-- The derivative of a flat function of `r`, divided by a power of `r` and multiplied by a smooth
function of `p`, is a sum of two functions of the same form, also at the zeros of `r`. -/
private theorem hasFDerivAt_flat_smul (dr : ∀ x, r x ≠ 0 → HasFDerivAt r (L (p x)) x)
    (dp : ∀ x, r x ≠ 0 → HasFDerivAt p ((r x)⁻¹ • A (p x)) x)
    (small : ∀ x, r x = 0 → r =O[𝓝 x] fun y ↦ ‖y - x‖)
    (bounded : ∀ x, r x = 0 → p =O[𝓝 x] fun _ ↦ (1 : ℝ))
    (hρ : ContDiff ℝ ∞ ρ) (flat : FlatAlong {0} ρ) (hH : ContDiff ℝ ∞ H) (k : ℕ) (x : D) :
    HasFDerivAt (fun x ↦ ((r x)⁻¹ ^ k * ρ (r x)) • H (p x))
      (((r x)⁻¹ ^ (k + 1) * ρ (r x)) •
          ((fderiv ℝ H (p x)).comp (A (p x)) - (k : ℝ) • (L (p x)).smulRight (H (p x))) +
        ((r x)⁻¹ ^ k * deriv ρ (r x)) • (L (p x)).smulRight (H (p x))) x := by
  by_cases hx : r x = 0
  · rw [hx, flat.zero rfl, (flat_deriv flat).zero rfl, mul_zero, mul_zero, zero_smul, zero_smul,
      add_zero]
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
    have tends : Tendsto r (𝓝 x) (𝓝 0) := (small x hx).trans_tendsto (tendsto_norm_sub_self x)
    have first := ((flat_isBigO hρ flat k).comp_tendsto tends).trans ((small x hx).pow 2)
    have second : (fun y ↦ H (p y)) =O[𝓝 x] fun _ ↦ (1 : ℝ) := by
      obtain ⟨C, hC⟩ := (bounded x hx).bound
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : X) C).exists_bound_of_continuousOn
        hH.continuous.continuousOn
      refine .of_bound B (hC.mono fun y hy ↦ ?_)
      rw [norm_one, mul_one] at hy ⊢
      exact hB _ (mem_closedBall_zero_iff.mpr hy)
    simpa using first.smul second
  · have d := ((hasDerivAt_inv_pow_mul hρ k hx).comp_hasFDerivAt x (dr x hx)).fun_smul
      ((hH.differentiable (by simp) (p x)).hasFDerivAt.comp x (dp x hx))
    refine d.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change ((r x)⁻¹ ^ k * ρ (r x)) • fderiv ℝ H (p x) ((r x)⁻¹ • A (p x) v) +
        ((-k * ((r x)⁻¹ ^ (k + 1) * ρ (r x)) + (r x)⁻¹ ^ k * deriv ρ (r x)) * L (p x) v) • H (p x) =
      ((r x)⁻¹ ^ (k + 1) * ρ (r x)) •
          (fderiv ℝ H (p x) (A (p x) v) - (k : ℝ) • (L (p x) v • H (p x))) +
        ((r x)⁻¹ ^ k * deriv ρ (r x)) • (L (p x) v • H (p x))
    rw [map_smul, pow_succ]
    module

/-- A flat function of `r`, divided by a power of `r` and multiplied by a smooth function of `p`,
is smooth. -/
private theorem contDiff_flat_smul (hL : ContDiff ℝ ∞ L) (hA : ContDiff ℝ ∞ A)
    (dr : ∀ x, r x ≠ 0 → HasFDerivAt r (L (p x)) x)
    (dp : ∀ x, r x ≠ 0 → HasFDerivAt p ((r x)⁻¹ • A (p x)) x)
    (small : ∀ x, r x = 0 → r =O[𝓝 x] fun y ↦ ‖y - x‖)
    (bounded : ∀ x, r x = 0 → p =O[𝓝 x] fun _ ↦ (1 : ℝ))
    (hρ : ContDiff ℝ ∞ ρ) (flat : FlatAlong {0} ρ) (hH : ContDiff ℝ ∞ H) (k : ℕ) :
    ContDiff ℝ ∞ fun x ↦ ((r x)⁻¹ ^ k * ρ (r x)) • H (p x) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n generalizing V ρ k with
  | zero =>
    have d := hasFDerivAt_flat_smul dr dp small bounded hρ flat hH k
    exact contDiff_zero.mpr (Differentiable.continuous fun x ↦ (d x).differentiableAt)
  | succ n ih =>
    have d := hasFDerivAt_flat_smul dr dp small bounded hρ flat hH k
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (d x).differentiableAt, by simp, ?_⟩
    rw [funext fun x ↦ (d x).fderiv]
    have h₁ : ContDiff ℝ ∞ fun z ↦ (L z).smulRight (H z) := hL.smulRight hH
    have h₂ : ContDiff ℝ ∞ fun z ↦ (fderiv ℝ H z).comp (A z) :=
      (hH.fderiv_right (by simp)).clm_comp hA
    exact (ih hρ flat (h₂.sub (h₁.const_smul (k : ℝ))) (k + 1)).add
      (ih (contDiff_infty_iff_deriv.mp hρ).2 (flat_deriv flat) h₁ k)

end Flat

/-! ### Polar coordinates

The map to polar coordinates sends `(s, y)` to `(|y|, s, |y|⁻¹ • y)`. -/

/-- The scalar product of the normal component with the direction `z.2.2`, as a linear form. -/
private def radialForm (z : ℝ × (E × Coord c)) : E × Coord c →L[ℝ] ℝ :=
  ∑ i, z.2.2 i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Coord c))

/-- The radius times the derivative of the map to polar coordinates, as a function of the polar
coordinates. -/
private def polarDeriv (z : ℝ × (E × Coord c)) : E × Coord c →L[ℝ] ℝ × (E × Coord c) :=
  (z.1 • radialForm z).prod ((z.1 • ContinuousLinearMap.fst ℝ E (Coord c)).prod
    (ContinuousLinearMap.snd ℝ E (Coord c) - (radialForm z).smulRight z.2.2))

omit [FiniteDimensional ℝ E] in
private theorem radialForm_apply (z : ℝ × (E × Coord c)) (v : E × Coord c) :
    radialForm z v = ∑ i, z.2.2 i * v.2 i := by
  simp [radialForm]

omit [FiniteDimensional ℝ E] in
private theorem polarDeriv_apply (z : ℝ × (E × Coord c)) (v : E × Coord c) :
    polarDeriv z v = (z.1 * radialForm z v, z.1 • v.1, v.2 - radialForm z v • z.2.2) := rfl

private theorem contDiff_radialForm : ContDiff ℝ ∞ (radialForm (E := E) (c := c)) := by
  refine contDiff_clm_apply_iff.mpr fun v ↦ ?_
  simp only [radialForm_apply]
  fun_prop

private theorem contDiff_polarDeriv : ContDiff ℝ ∞ (polarDeriv (E := E) (c := c)) := by
  refine contDiff_clm_apply_iff.mpr fun v ↦ ?_
  simp only [polarDeriv_apply, radialForm_apply]
  fun_prop

omit [FiniteDimensional ℝ E] in
/-- Away from the zero section the derivative of the radius is the scalar product with the
direction. -/
private theorem hasFDerivAt_radius {x : E × Coord c} (hx : radius x.2 ≠ 0) :
    HasFDerivAt (fun x : E × Coord c ↦ radius x.2)
      (radialForm (radius x.2, x.1, (radius x.2)⁻¹ • x.2)) x := by
  have ne : ∑ i, x.2 i ^ 2 ≠ 0 := fun h ↦ hx (by rw [radius, h, Real.sqrt_zero])
  have d (i : Fin c) : HasFDerivAt (fun x : E × Coord c ↦ x.2 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Coord c))) x :=
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Coord c))).hasFDerivAt
  refine ((HasFDerivAt.fun_sum fun i _ ↦ (d i).pow 2).sqrt ne).congr_fderiv ?_
  rw [radialForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  change 1 / (2 * radius x.2) * _ = (radius x.2)⁻¹ * x.2 i
  rw [pow_one, two_nsmul]
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivative of the map to polar coordinates away from the zero section. -/
private theorem hasFDerivAt_polar {x : E × Coord c} (hx : radius x.2 ≠ 0) :
    HasFDerivAt (fun x : E × Coord c ↦ (radius x.2, x.1, (radius x.2)⁻¹ • x.2))
      ((radius x.2)⁻¹ • polarDeriv (radius x.2, x.1, (radius x.2)⁻¹ • x.2)) x := by
  have d := hasFDerivAt_radius hx
  refine (d.prodMk (hasFDerivAt_fst.prodMk
    (((hasDerivAt_inv hx).comp_hasFDerivAt x d).fun_smul hasFDerivAt_snd))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  change (radialForm _ v, v.1,
      (radius x.2)⁻¹ • v.2 + (-(radius x.2 ^ 2)⁻¹ * radialForm _ v) • x.2) =
    (radius x.2)⁻¹ • (radius x.2 * radialForm _ v, radius x.2 • v.1,
      v.2 - radialForm _ v • ((radius x.2)⁻¹ • x.2))
  rw [Prod.smul_mk, Prod.smul_mk, smul_eq_mul, inv_mul_cancel_left₀ hx, inv_smul_smul₀ hx]
  congr 2
  module

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Near a point of the zero section the radius is at most a constant times the distance. -/
private theorem isBigO_radius {x : E × Coord c} (hx : radius x.2 = 0) :
    (fun x : E × Coord c ↦ radius x.2) =O[𝓝 x] fun y ↦ ‖y - x‖ := by
  refine .of_bound (Real.sqrt c) (.of_forall fun y ↦ ?_)
  rw [norm_norm, Real.norm_of_nonneg (radius_nonneg _)]
  refine (radius_le y.2).trans ?_
  have le := norm_snd_le (y - x)
  rw [Prod.snd_sub, radius_eq_zero.mp hx, sub_zero] at le
  gcongr

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The map to polar coordinates is locally bounded. -/
private theorem isBigO_polar (x : E × Coord c) :
    (fun x : E × Coord c ↦ (radius x.2, x.1, (radius x.2)⁻¹ • x.2)) =O[𝓝 x]
      fun _ ↦ (1 : ℝ) := by
  have h₁ : (fun x : E × Coord c ↦ radius x.2) =O[𝓝 x] fun _ ↦ (1 : ℝ) :=
    (continuous_radius.comp continuous_snd).continuousAt.isBigO_one ℝ
  have h₂ : (fun x : E × Coord c ↦ x.1) =O[𝓝 x] fun _ ↦ (1 : ℝ) :=
    continuous_fst.continuousAt.isBigO_one ℝ
  have h₃ : (fun x : E × Coord c ↦ (radius x.2)⁻¹ • x.2) =O[𝓝 x] fun _ ↦ (1 : ℝ) := by
    refine .of_bound 1 (.of_forall fun y ↦ ?_)
    rw [norm_one, mul_one, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg (radius_nonneg _)]
    exact inv_mul_le_one_of_le₀ (abs_le_radius y.2 i) (radius_nonneg _)
  exact h₁.prod_left (h₂.prod_left h₃)

/-- Let `ρ` be flat at zero and `h` smooth. The function `|y|⁻ᵏ ρ(|y|) h(|y|, s, |y|⁻¹ • y)` of
`(s, y)`, which vanishes for `y = 0`, is smooth. -/
theorem contDiff_polar {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (flat : FlatAlong {0} ρ)
    {h : ℝ × (E × Coord c) → ℝ} (hh : ContDiff ℝ ∞ h) (k : ℕ) :
    ContDiff ℝ ∞ fun x : E × Coord c ↦
      (radius x.2)⁻¹ ^ k * ρ (radius x.2) * h (radius x.2, x.1, (radius x.2)⁻¹ • x.2) := by
  exact contDiff_flat_smul contDiff_radialForm contDiff_polarDeriv (fun _ ↦ hasFDerivAt_radius)
    (fun _ ↦ hasFDerivAt_polar) (fun _ ↦ isBigO_radius) (fun x _ ↦ isBigO_polar x) hρ flat hh k

end Resolution
