import Hopf.RemarkMetrics

/-!
# Wulle's dimension-three tensors in the reduced Cheeger model
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Cheeger.Parametric

/-- The diagonal and relative rotations give Wulle's symmetrized first-order mode. -/
theorem mode_eq_wulle (a : Vec) (p : E) :
    mode a p = (1/2 : ℝ) • (symProd p (orbit p (p.1 + p.2)) (orbit p a) -
      symProd p (orbit p (p.2 - p.1)) (rotateX p a - rotateY p a)) := by
  have plus : orbit p (p.1 + p.2) = rotateX p p.2 + rotateY p p.1 := by
    ext <;> dsimp [orbit, rotateX, rotateY, cross] <;> ring
  have minus : orbit p (p.2 - p.1) = rotateX p p.2 - rotateY p p.1 := by
    ext <;> dsimp [orbit, rotateX, rotateY, cross] <;> ring
  have split : orbit p a = rotateX p a + rotateY p a := by
    ext <;> simp [orbit, rotateX, rotateY]
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [mode, plus, minus, split, add_apply, sub_apply, smul_apply, smul_eq_mul,
    symProd_apply, map_add, map_sub]
  ring

/-- The Hodge vector of the two-form ξ₊, with the wedge represented by the cross product. -/
def xiPlus (p W : E) : Vec :=
  (cross p.1 W.1 + cross p.2 W.2) -
    (dot p.1 p.2 / 2) • (cross p.2 W.1 + cross p.1 W.2) +
    ((dot W.2 p.1 - dot W.1 p.2) / 3) • cross p.1 p.2

private theorem triple (x a y : Vec) :
    cross x (cross a y) = dot x y • a - dot x a • y := by
  ext <;> dsimp [dot, cross] <;> ring

/-- The adjugate identity for the Gram matrix of the two base vectors. -/
private theorem normalProjection (x y m : Vec) (hx : dot x x = 1) (hy : dot y y = 1) :
    dot m (cross x y) • cross x y = (1 - dot x y ^ 2) • m -
      (dot x m - dot x y * dot y m) • x - (dot y m - dot x y * dot x m) • y := by
  have gram : dot m (cross x y) • cross x y =
      (dot x x * dot y y - dot x y ^ 2) • m -
      (dot y y * dot x m - dot x y * dot y m) • x -
      (dot x x * dot y m - dot x y * dot x m) • y := by
    ext <;> dsimp [dot, cross] <;> ring
  simpa only [hx, hy, one_mul] using gram

/-- The time-one cometric adds the total angular momentum `s + t` to each rotation. -/
private theorem xiPlus_rotations (x y s t : Vec) (hx : dot x x = 1) (hy : dot y y = 1)
    (hs : dot x s = 0) (ht : dot y t = 0) :
    xiPlus (x, y) (cross (s + (s + t)) x, cross (t + (s + t)) y) =
      ((4 - dot x y ^ 2) / 2) • (s + t) := by
  have delta : (dot (cross (t + (s + t)) y) x - dot (cross (s + (s + t)) x) y) / 3 =
      -dot (s + t) (cross x y) := by
    dsimp [dot, cross]
    ring
  have add (u v w : Vec) : dot u (v + w) = dot u v + dot u w := dot_add_right _ _ _
  simp only [xiPlus, delta, neg_smul, normalProjection x y _ hx hy, triple, add, hs, ht,
    hx, hy, dot_comm y x, zero_add, add_zero, one_smul]
  module

/-- The Hodge vector after applying the time-one Cheeger cometric to a tangent vector. -/
theorem xiPlus_downMap {p V : E} (hp : unitSphereProduct p) (hV : tangentAt p V) :
    xiPlus p (downMap 1 p V) = ((4 - dot p.1 p.2 ^ 2) / 2) • orbitAdj p V := by
  let s := cross p.1 V.1
  let t := cross p.2 V.2
  have recover (x u : Vec) (hx : dot x x = 1) (hu : dot x u = 0) :
      cross (cross x u) x = u := by
    have e : cross (cross x u) x = -(cross x (cross x u)) := by
      ext <;> dsimp [cross] <;> ring
    rw [e, triple, hu, hx, zero_smul, one_smul, zero_sub, neg_neg]
  have add (a b x : Vec) : cross (a + b) x = cross a x + cross b x := by
    ext <;> dsimp [cross] <;> ring
  have perp (x u : Vec) : dot x (cross x u) = 0 := by dsimp [cross, dot]; ring
  have hd : downMap 1 p V = (cross (s + (s + t)) p.1, cross (t + (s + t)) p.2) := by
    rw [downMap_apply, one_smul]
    change (V.1 + cross (s + t) p.1, V.2 + cross (s + t) p.2) = _
    rw [add s (s + t), add t (s + t), recover _ _ hp.1 hV.1, recover _ _ hp.2 hV.2]
  rw [hd]
  exact xiPlus_rotations p.1 p.2 s t hp.1 hp.2 (perp _ _) (perp _ _)

/-- Pairing a diagonal rotation in the actual half Cheeger metric with a tangent vector. -/
theorem half_orbit_eq_xiPlus {p W : E} (hp : unitSphereProduct p) (hW : tangentAt p W)
    (a : Vec) : half p (orbit p a) W = dot a (xiPlus p W) / (4 - dot p.1 p.2 ^ 2) := by
  have ht : (0 : ℝ) ≤ 1 := zero_le_one
  have hxi := xiPlus_downMap hp (primal_tangent ht hW)
  rw [down_primal ht] at hxi
  have hden := eight_le_denominator p hp
  unfold denominator at hden
  have hn : 4 - dot p.1 p.2 ^ 2 ≠ 0 := by linarith
  change 1/2 * metric 1 p (orbit p a) W = _
  rw [metric_symm ht, metric_apply, dot6_comm, orbit_adjoint, hxi]
  change _ = dot a (scale3 _ _) / _
  rw [dot_scale_right]
  field_simp [hn]

/-- The diagonal value of the quadratic correction in Hodge coordinates. -/
theorem rotationSq_eq_xiPlus_sq {p W : E} (hp : unitSphereProduct p) (hW : tangentAt p W)
    (a : Vec) : rotationSq a p W W = (dot a (xiPlus p W))^2 / (4 - dot p.1 p.2 ^ 2)^2 := by
  rw [rotationSq_apply, half_orbit_eq_xiPlus hp hW, ← sq, div_pow]

end Hopf.Ambient.Reduction.Auxiliary
