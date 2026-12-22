module

public import Submersion.Factorization.Compression.SignedNorm

/-!
# Velocity and acceleration of a unit curve with signed speed
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {q : ℝ → H} {I : Set ℝ} {h : ℝ → ℝ} {x : ℝ}

structure UnitCurve (I : Set ℝ) (q : ℝ → H) : Prop where
  op : IsOpen I
  regular : ContDiffOn ℝ 2 q I
  unit : ∀ t ∈ I, ‖q t‖ = 1

structure Motion (I : Set ℝ) (q : ℝ → H) (h : ℝ → ℝ) : Prop extends UnitCurve I q where
  rate : ContDiffOn ℝ 1 h I
  speed : ∀ t ∈ I, ‖deriv q t‖^2 = h t ^ 2

theorem UnitCurve.velocity (d : UnitCurve I q) : ContDiffOn ℝ 1 (deriv q) I :=
  d.regular.deriv_of_isOpen d.op (by norm_num)

theorem UnitCurve.dq (d : UnitCurve I q) (hx : x ∈ I) : HasDerivAt q (deriv q x) x :=
  ((d.regular.contDiffAt (d.op.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem UnitCurve.ddq (d : UnitCurve I q) (hx : x ∈ I) :
    HasDerivAt (deriv q) (deriv (deriv q) x) x :=
  ((d.velocity.contDiffAt (d.op.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt

theorem UnitCurve.tangent (d : UnitCurve I q) (hx : x ∈ I) : ⟪q x, deriv q x⟫_ℝ = 0 := by
  have e : HasDerivAt (fun _ : ℝ ↦ (1:ℝ)) (2 * ⟪q x, deriv q x⟫_ℝ) x := by
    apply (d.dq hx).norm_sq.congr_of_eventuallyEq
    filter_upwards [d.op.eventually_mem hx] with t ht
    rw [d.unit _ ht, one_pow]
  linarith only [e.unique (hasDerivAt_const x (1:ℝ))]

theorem Motion.radial (d : Motion I q h) (hx : x ∈ I) :
    ⟪q x, deriv (deriv q) x⟫_ℝ = -(h x)^2 := by
  have e : HasDerivAt (fun _ : ℝ ↦ (0:ℝ))
      (⟪q x, deriv (deriv q) x⟫_ℝ + ⟪deriv q x, deriv q x⟫_ℝ) x :=
    ((d.dq hx).inner ℝ (d.ddq hx)).congr_of_eventuallyEq
      ((d.op.eventually_mem hx).mono fun _ ht ↦ (d.tangent ht).symm)
  rw [real_inner_self_eq_norm_sq, d.speed _ hx] at e
  exact eq_neg_of_add_eq_zero_left (e.unique (hasDerivAt_const x (0:ℝ)))

theorem Motion.mixed (d : Motion I q h) (hx : x ∈ I) :
    ⟪deriv q x, deriv (deriv q) x⟫_ℝ = h x * deriv h x := by
  have e : HasDerivAt (fun t ↦ h t ^ 2)
      (2 * ⟪deriv q x, deriv (deriv q) x⟫_ℝ) x :=
    (d.ddq hx).norm_sq.congr_of_eventuallyEq
      ((d.op.eventually_mem hx).mono fun _ ht ↦ (d.speed _ ht).symm)
  have dh := (d.rate.differentiableOn one_ne_zero).differentiableAt (d.op.mem_nhds hx)
  have a := e.unique (dh.hasDerivAt.fun_pow 2)
  norm_num at a
  linarith

theorem Motion.minimum (d : Motion I q h) (hx : x ∈ I)
    (le : |deriv h x| ≤ ‖deriv (deriv q) x‖) :
    h x ^ 4 + deriv h x ^ 2 ≤ ‖deriv (deriv q) x‖^2 := by
  by_cases z : h x = 0
  · simpa [z] using pow_le_pow_left₀ (abs_nonneg _) le 2
  let v := deriv (deriv q) x + (h x)^2 • q x
  have e : ‖v‖^2 = ‖deriv (deriv q) x‖^2 - h x ^ 4 := by
    unfold v
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, d.radial hx,
      norm_smul, d.unit _ hx, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have test := abs_real_inner_le_norm (deriv q x) v
  rw [show ⟪deriv q x, v⟫_ℝ = h x * deriv h x by
    unfold v
    rw [inner_add_right, d.mixed hx, real_inner_smul_right, real_inner_comm,
      d.tangent hx, mul_zero, add_zero]] at test
  have r := pow_le_pow_left₀ (abs_nonneg _) test 2
  rw [sq_abs, mul_pow, mul_pow, d.speed _ hx] at r
  have b := (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero z)).mp r
  linarith only [e, b]

end Submersion.Factorization.Compression
