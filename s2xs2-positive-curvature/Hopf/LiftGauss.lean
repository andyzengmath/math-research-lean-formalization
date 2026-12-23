import Hopf.LiftConnection

/-!
# Curvature from the moving derivative

Differentiating the lowered connection gives the commutator upstairs and
two pairings of lifted derivatives. Their tangential parts cancel both
Christoffel terms in the curvature numerator.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

attribute [local irreducible] chartMetric gForm field position

def comm (p u v : E) : Total :=
  let Y := field p
  D (omega Y u) (second Y v v) u 0 - D (omega Y v) (second Y u v) v 0

def numerator (p u v : E) : ℝ :=
  let H := chartMetric 0 0 p
  curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v

private theorem lower_difference (H : E → Form) (h : ContDiff ℝ ∞ H) (u v : E) :
    let F := fderiv ℝ (fderiv ℝ H) 0
    (F u v v u + F v u u v - F u u v v - F v v u u)/2 =
      lower (F u) v v u - lower (F v) u v u := by
  have symm := (h.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) u v
  simp only [lower_apply, symm]
  ring

theorem gauss_numerator {p : E} (hp : unitSphereProduct p) (u v : E) :
    numerator p u v = 3/2 * (pair (comm p u v) (field p u 0) +
      pair (residual p v v) (residual p u u) - pair (residual p u v) (residual p v u)) := by
  let H := chartMetric 0 0 p
  let F := fderiv ℝ (fderiv ℝ H) 0
  change (F u v v u + F v u u v - F u u v v - F v v u u)/2 +
    H 0 (connection p u v) (connection p u v) - H 0 (connection p u u) (connection p v v) = _
  rw [lower_difference H (chartMetric_smooth 0 0 hp), lift_lower_d hp, lift_lower_d hp,
    comm, pair_sub]
  have h₁ := residual_pair hp v v u u
  have h₂ := residual_pair hp u v v u
  rw [chartMetric_symm 0 0 p 0 (connection p v v)] at h₁
  have eq : chartMetric 0 0 p 0 (connection p u v) (connection p v u) =
      chartMetric 0 0 p 0 (connection p u v) (connection p u v) := by
    rw [connection_symm hp v u]
  rw [eq] at h₂
  dsimp only [H]
  linarith only [h₁, h₂]

end Hopf.Ambient.Cheeger
