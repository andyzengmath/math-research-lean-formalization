import Hopf.MovingRows

/-!
# Angular derivatives of the lowered first deformation symbols

We use the original chart for the Hessian and the moving angular frame for
differentiating the rows. The speed and the two normal components are
stationary, leaving only the signed derivative of the cosine.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

private theorem speed_product {g : ℝ → ℝ} {k : ℝ} (hg : HasDerivAt g k 0) :
    HasDerivAt (fun t ↦ speed t * g t) k 0 := by
  have h : HasDerivAt speed 0 0 := by
    have a := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 4)
    apply (a.inv (by norm_num)).congr_deriv
    norm_num
  apply (h.mul hg).congr_deriv
  norm_num [speed]

attribute [local irreducible] lower timeBlock

theorem angular_hessian {z : Anchor} (hz : z ∈ anchors) (r s : ℝ) :
    let p := z.1
    let m := z.2
    let u := torusU p m
    let v := torusV p m
    let w := axial m r s
    let C := dot p.1 p.2
    let S := dot m (cross p.1 p.2)
    let μ := dot eA m
    let ν := dot eB m
    let H := fderiv ℝ (fderiv ℝ (timeBlock 0 p)) 0
    lower (H u) v v w = S * rateZ μ ν C r s ∧
    lower (H u) u v w = S * rateY μ ν C r s ∧
    lower (H v) u u w = -S * rateX μ ν C r s ∧
    lower (H v) u v w = -S * rateY μ ν C r s := by
  let u := torusU z.1 z.2
  let v := torusV z.1 z.2
  let w := axial z.2 r s
  let μ := dot eA z.2
  let ν := dot eB z.2
  obtain ⟨a, b⟩ := cosine_rates hz
  obtain ⟨x, y⟩ := height_rates hz u w
  obtain ⟨X, Y⟩ := height_rates hz v w
  obtain ⟨_, uy, uz⟩ := row_derivatives μ ν a x y
  obtain ⟨vx, vy, _⟩ := row_derivatives μ ν b X Y
  obtain ⟨c, d, e⟩ := start_rates hz u r s
  obtain ⟨C, D, E⟩ := start_rates hz v r s
  dsimp only [w] at uy uz vx vy
  rw [c, d, e] at uy uz
  rw [C, D, E] at vx vy
  have g := lower_rate hz.1 u v v w
  have h := lower_rate hz.1 u u v w
  have i := lower_rate hz.1 v u u w
  have j := lower_rate hz.1 v u v w
  dsimp only [u, v] at g h i j
  simp_rw [fun t ↦ (moving_rows hz t w).1] at g
  simp_rw [fun t ↦ (moving_rows hz t w).2.1] at h
  simp_rw [fun t ↦ (moving_rows hz t w).2.2.1] at i
  simp_rw [fun t ↦ (moving_rows hz t w).2.2.2] at j
  exact ⟨g.unique uz, h.unique (speed_product uy), i.unique vx, j.unique (speed_product vy)⟩

end Hopf.Ambient.Deformation
