import Hopf.CoeffBackNumerator

/-! Pure plane-slope coefficient for the initial half-Cheeger metric. -/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary
open Cheeger Deformation Slope
open Cheeger.Parametric

namespace CoeffBack

private theorem quadratic_ray (c a b t : ℝ) :
    slopeQuad c (-(t*a)) (t*b) = t^2 * slopeQuad c (-a) b := by
  unfold slopeQuad
  ring

private theorem residue_ray (c s α β γ δ t : ℝ) :
    residue c s (t*α) (t*β) (t*γ) (t*δ) = t^2 * residue c s α β γ δ := by
  unfold residue
  ring

theorem ray_num (z : Axes) (v : Four) (t : ℝ) :
    let c := dot z.val.1.1 z.val.1.2
    let s := dot z.val.2 (cross z.val.1.1 z.val.1.2)
    let x := slopeRay z v t
    let Q := slopeQuad c (-v.2.2.1) v.2.2.2 + slopeQuad (-c) (-v.1) v.2.1
    let r := residue c s v.1 v.2.1 v.2.2.1 v.2.2.2
    3/2 * curvatureNum 1 x.p x.u x.v = t^2 * (Q + t^2 * (3/4 * r^2)) := by
  have e := graph_num z.property (t*v.1) (t*v.2.1) (t*v.2.2.1) (t*v.2.2.2)
  dsimp only at e ⊢
  rw [quadratic_ray, quadratic_ray, residue_ray] at e
  exact e.trans (by ring)

theorem second (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun t : ℝ ↦ t^2 * g t)) 0 / 2 = g 0 := by
  have h := iteratedDeriv_fun_mul (n := 2)
    (show ContDiffAt ℝ 2 (fun t : ℝ ↦ t^2) 0 by fun_prop) hg
  norm_num [Finset.sum_range_succ, iteratedDeriv_pow, Nat.descFactorial, Nat.choose] at h
  rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  rw [h]
  ring

end CoeffBack

open CoeffBack in
theorem ray_background (z : Axes) (v : Four) :
    rayCoeff (fun P _ ↦ Parametric.curvature 1 P) z v =
      slopeQuad (dot z.val.1.1 z.val.1.2) (-v.2.2.1) v.2.2.2 +
      slopeQuad (-dot z.val.1.1 z.val.1.2) (-v.1) v.2.1 := by
  let c := dot z.val.1.1 z.val.1.2
  let s := dot z.val.2 (cross z.val.1.1 z.val.1.2)
  let Q := slopeQuad c (-v.2.2.1) v.2.2.2 + slopeQuad (-c) (-v.1) v.2.1
  let r := residue c s v.1 v.2.1 v.2.2.1 v.2.2.2
  let g := fun t : ℝ ↦ (4/3)*(Q + t^2 * (3/4 * r^2)) / rayGram z v t
  have he (t : ℝ) : Parametric.curvature 1 (plane (slopeRay z v t)) = t^2 * g t := by
    rw [curvature_plane (by norm_num)]
    let x := slopeRay z v t
    change 2 * (curvatureNum 1 x.p x.u x.v / rayGram z v t) = t^2 * g t
    have h : 3/2 * curvatureNum 1 x.p x.u x.v = t^2 * (Q + t^2 * (3/4 * r^2)) :=
      ray_num z v t
    calc
      _ = (4/3)*(3/2 * curvatureNum 1 x.p x.u x.v) / rayGram z v t := by ring
      _ = _ := by rw [h]; dsimp only [g]; ring
  have hg : ContDiffAt ℝ 2 g 0 :=
    ContDiffAt.div (by fun_prop) (rayGram_smooth z v) (by rw [rayGram_zero]; norm_num)
  unfold rayCoeff
  rw [funext he, CoeffBack.second g hg]
  change (4/3)*(Q + 0^2 * (3/4 * r^2)) / rayGram z v 0 = Q
  rw [rayGram_zero]
  ring

end Hopf.Ambient.Reduction.Auxiliary
