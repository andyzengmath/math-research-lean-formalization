module

public import Submersion.Division.Diagonal
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Module

/-!
# Smoothness through the whole zero set

Differentiate the family of quotients indexed by all powers of the
divisor. At the zero set the quadratic estimate gives the zero Fréchet
derivative directly. The induction allows the target to change into a
space of continuous linear maps.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Division

open Asymptotics

variable {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set D} {f : D → V} {r : D → ℝ} {x : D}

def quotient (r : D → ℝ) (s : ℕ) (f : D → V) (x : D) := (r x ^ s)⁻¹ • f x

theorem Dominates.quadratic (h : Dominates S r f) (hx : x ∈ S) (s : ℕ) :
    ∀ᶠ y in 𝓝 x, ‖quotient r s f y‖ ≤ ‖y - x‖^2 := by
  filter_upwards [h x hx 0 s] with y hy
  rw [norm_iteratedFDeriv_zero] at hy
  rw [quotient, norm_smul, norm_inv]
  by_cases z : r y ^ s = 0
  · rw [z, norm_zero, inv_zero, zero_mul]
    positivity
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr z)).mpr hy

theorem Dominates.at_zero (h : Dominates S r f) (flat : FlatAlong S f)
    (hx : x ∈ S) (s : ℕ) : HasFDerivAt (quotient r s f) (0 : D →L[ℝ] V) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c pc
  have add : Tendsto (fun t ↦ x+t) (𝓝 (0:D)) (𝓝 x) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:D)) _).const_add x
  have q0 : quotient r s f x = 0 := by rw [quotient, flat.zero hx, smul_zero]
  filter_upwards [add.eventually (h.quadratic hx s), (continuousAt_id.norm.eventually
    (gt_mem_nhds (show ‖(0:D)‖ < c by simpa using pc)))] with y hy small
  simp only [add_sub_cancel_left] at hy
  simp only [q0, show (0 : D →L[ℝ] V) y = 0 from rfl, sub_zero]
  rw [sq] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right (le_of_lt small) (norm_nonneg _))

theorem inv_power_deriv (s : ℕ) {a : ℝ} (nz : a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ s)⁻¹) (-(s:ℝ) * (a ^ (s+1))⁻¹) a := by
  convert ((hasDerivAt_id' a).fun_pow s).fun_inv (pow_ne_zero _ nz) using 1
  cases s with
  | zero => simp
  | succ s =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

def slope (r : D → ℝ) (s : ℕ) (f : D → V) (x : D) : D →L[ℝ] V :=
  quotient r s (fderiv ℝ f) x -
    (s : ℝ) • (fderiv ℝ r x).smulRight (quotient r (s+1) f x)

theorem quotient_deriv (sr : ContDiff ℝ ∞ r) (nz : ∀ x ∉ S, r x ≠ 0)
    (sf : ContDiff ℝ ∞ f) (flat : FlatAlong S f) (h : Dominates S r f)
    (s : ℕ) (x : D) : HasFDerivAt (quotient r s f) (slope r s f x) x := by
  by_cases hx : x ∈ S
  · have z : slope r s f x = 0 := by
      simp [slope, quotient, flat.zero hx, flat.fderiv.zero hx]
    rw [z]
    exact h.at_zero flat hx s
  have d := (inv_power_deriv s (nz x hx)).comp_hasFDerivAt x
    (sr.differentiable (by simp) x).hasFDerivAt
  have b := d.fun_smul (sf.differentiable (by simp) x).hasFDerivAt
  convert b using 1
  · rfl
  · ext v
    change (r x ^ s)⁻¹ • fderiv ℝ f x v -
        (s : ℝ) • (fderiv ℝ r x v • ((r x ^ (s+1))⁻¹ • f x)) =
      (r x ^ s)⁻¹ • fderiv ℝ f x v + (-(s:ℝ) * (r x ^ (s+1))⁻¹ * fderiv ℝ r x v) • f x
    module

theorem smooth_quotient (sr : ContDiff ℝ ∞ r) (nz : ∀ x ∉ S, r x ≠ 0)
    (sf : ContDiff ℝ ∞ f) (flat : FlatAlong S f) (h : Dominates S r f) (s : ℕ) :
    ContDiff ℝ ∞ (quotient r s f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing V s with
  | zero =>
    have d : Differentiable ℝ (quotient r s f) :=
      fun x ↦ (quotient_deriv sr nz sf flat h s x).differentiableAt
    simpa using d.continuous
  | succ n ih =>
    have df := quotient_deriv sr nz sf flat h s
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (df x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (quotient r s f) = slope r s f from funext fun x ↦ (df x).fderiv]
    have der := ih (sf.fderiv_right (by simp)) flat.fderiv h.next s
    have next := ih sf flat h (s+1)
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ D V
    have dr : ContDiff ℝ n (fderiv ℝ r) := sr.fderiv_right (by simp)
    exact der.sub (((L.contDiff.comp dr).clm_apply next).const_smul (s:ℝ))

theorem quotient_next (nz : ∀ x ∉ S, r x ≠ 0) (flat : FlatAlong S f) (s : ℕ) :
    quotient r s f = fun x ↦ r x • quotient r (s+1) f x := by
  funext x
  by_cases hx : x ∈ S
  · simp [quotient, flat.zero hx]
  rw [quotient, quotient, pow_succ, mul_inv_rev, ← smul_smul, smul_inv_smul₀ (nz x hx)]

theorem flat_quotient (sr : ContDiff ℝ ∞ r) (fr : FlatAlong S r) (nz : ∀ x ∉ S, r x ≠ 0)
    (sf : ContDiff ℝ ∞ f) (flat : FlatAlong S f) (h : Dominates S r f) (s : ℕ) :
    FlatAlong S (quotient r s f) := by
  rw [quotient_next nz flat s]
  exact fr.smul sr (smooth_quotient sr nz sf flat h (s+1))

end Submersion.Division
