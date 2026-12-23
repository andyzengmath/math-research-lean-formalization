import Hopf.CoeffHalf
import Hopf.InteriorAxis

/-!
# A single bending mode at an anchored pair

The angular and normal entries use the sum and difference coordinates on both factors.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary
open Cheeger Deformation Cheeger.Parametric Surface

private theorem half_smooth_at (p : E) : ContDiffAt ℝ ∞ half p :=
  (contDiffAt_const (c := (1/2 : ℝ))).smul
    (smooth_metric contDiffAt_const contDiffAt_id (by norm_num : (0 : ℝ) ≤ 1))

/-- The ambient one-mode tensor is smooth, including at collinear pairs. -/
theorem mode_smooth (e : Vec) (p : E) : ContDiffAt ℝ ∞ (mode e) p := by
  have outer {α β : E → Covector} (ha : ContDiffAt ℝ ∞ α p) (hb : ContDiffAt ℝ ∞ β p) :
      ContDiffAt ℝ ∞ (fun q ↦ (α q).smulRight (β q)) p := by
    apply smooth_operator
    exact (ha.fst'.clm_apply contDiffAt_snd).smul hb.fst'
  have symm {V W : E → E} (hv : ContDiffAt ℝ ∞ V p) (hw : ContDiffAt ℝ ∞ W p) :
      ContDiffAt ℝ ∞ (fun q ↦ symProd q (V q) (W q)) p := by
    have ha := (half_smooth_at p).clm_apply hv
    have hb := (half_smooth_at p).clm_apply hw
    exact (contDiffAt_const (c := (1/2 : ℝ))).smul ((outer ha hb).add (outer hb ha))
  unfold mode rotateX rotateY
  apply ContDiffAt.add <;> apply symm <;> fun_prop

private theorem half_swap (p u v : E) : half p u v = half p v u :=
  congrArg ((1/2 : ℝ) * ·) (metric_symm (by norm_num : (0 : ℝ) ≤ 1) p u v)

/-- Angular covectors of rotations about an axis with unit axial component. -/
private def lambdaX (i : Param) : ℝ := i.1 / 6 + i.2 / 2
private def lambdaY (i : Param) : ℝ := i.1 / 6 - i.2 / 2

private theorem along_pair {z : Anchor} (hz : z ∈ anchors) (i : Param) (v : E) :
    half z.1 (along z i) v =
      lambdaX i * dot (cross z.2 z.1.1) v.1 + lambdaY i * dot (cross z.2 z.1.2) v.2 := by
  change 1/2 * dot6 (primal 1 z.1 (torusVector _ _ _ _)) v = _
  rw [primal_torusVector (by norm_num) hz.1 hz.2.2]
  have scaled (a : ℝ) (u w : Vec) : dot (scale3 a u) w = a * dot u w := by
    rw [dot_comm, dot_scale_right, dot_comm w]
  dsimp only [dot6, torusVector, splitPair, lambdaX, lambdaY]
  rw [scaled, scaled]
  ring

private theorem label_along {z : Anchor} (hz : z ∈ anchors) (e : Vec) (i : Param) :
    half z.1 (rotateX z.1 e) (along z i) = dot e z.2 * lambdaX i ∧
      half z.1 (rotateY z.1 e) (along z i) = dot e z.2 * lambdaY i := by
  have rot (x : Vec) (hx : dot x x = 1) (hp : dot z.2 x = 0) :
      dot (cross z.2 x) (cross e x) = dot e z.2 := by
    have h : dot (cross z.2 x) (cross e x) =
        dot e z.2 * dot x x - dot e x * dot z.2 x := by dsimp [dot, cross]; ring
    simp [h, hx, hp]
  have zero (u : Vec) : dot u 0 = 0 := by simp [dot]
  rw [half_swap _ (rotateX _ _), half_swap _ (rotateY _ _), along_pair hz, along_pair hz]
  simp [rotateX, rotateY, rot _ hz.1.1 hz.2.2.1, rot _ hz.1.2 hz.2.2.2, zero, mul_comm]

private def normalX (s : ℝ) : Param := (-s / 2, -s / 2)
private def normalY (s : ℝ) : Param := (s / 2, -s / 2)

private theorem cross_normals {z : Anchor} (hz : z ∈ anchors) :
    rotateX z.1 z.1.2 = across z (normalX (sAxis z)) ∧
      rotateY z.1 z.1.1 = across z (normalY (sAxis z)) := by
  have phase : dot z.2 (cross z.1.1 z.1.2) = sAxis z := by dsimp [sAxis, dot, cross]; ring
  have hy := (cross_along_anchor hz.2.1 hz.2.2).trans (congrArg (· • z.2) phase)
  have hx : cross z.1.2 z.1.1 = -cross z.1.1 z.1.2 := by ext <;> simp [cross] <;> ring
  simp only [rotateX, rotateY, hx, hy, across, axial, normalX, normalY]
  rw [show -sAxis z / 2 + -sAxis z / 2 = -sAxis z by ring,
    show sAxis z / 2 + -sAxis z / 2 = 0 by ring,
    show sAxis z / 2 - -sAxis z / 2 = sAxis z by ring]
  simp

private theorem cross_along_zero {z : Anchor} (hz : z ∈ anchors) (i : Param) :
    half z.1 (rotateX z.1 z.1.2) (along z i) = 0 ∧
      half z.1 (rotateY z.1 z.1.1) (along z i) = 0 := by
  rw [(label_along hz _ _).1, (label_along hz _ _).2, dot_comm z.1.2 z.2,
    dot_comm z.1.1 z.2, hz.2.2.2, hz.2.2.1]
  simp

/-- Angular-normal block of the lowered, symmetrized mode. -/
theorem mode_mixed {z : Anchor} (hz : z ∈ anchors) (e : Vec) (i n : Param) :
    mode e z.1 (along z i) (across z n) =
      dot e z.2 * bendEntry (cAxis z) (sAxis z) i n := by
  simp only [mode, _root_.add_apply, symProd_apply]
  rw [(cross_along_zero hz i).1, (cross_along_zero hz i).2, (label_along hz e i).1,
    (label_along hz e i).2, (cross_normals hz).1, (cross_normals hz).2, half_across hz,
    half_across hz]
  dsimp [bendEntry, normalPair, normalX, normalY, lambdaX, lambdaY]
  ring

private theorem lower_rate {p N W : E} {q V : ℝ → E} (h0 : q 0 = p)
    (hq : HasDerivAt q N 0) (hv : HasDerivAt V W 0) (u : E) :
    HasDerivAt (fun t ↦ half (q t) (V t) u)
      (fderiv ℝ half p N u (V 0) + half p u W) 0 := by
  have hh := ((half_smooth_at p).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hq h0.symm
  rw [show (fun t ↦ half (q t) (V t) u) = (fun t ↦ half (q t) u (V t)) from
    funext (fun t ↦ half_swap _ _ _)]
  simpa only [Function.comp_apply, map_zero, add_zero, h0] using
    ((hh.clm_apply (hasDerivAt_const (0 : ℝ) u)).clm_apply hv)

private theorem angular_cross_rate {m x y : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (hmx : dot m x = 0) (a b : ℝ) :
    dot (cross m x) (Cheeger.crossRate y x (b • m) (a • m)) = b - dot x y * a := by
  have h : dot (cross m x) (Cheeger.crossRate y x (b • m) (a • m)) =
      b * (dot m m * dot x x - dot m x ^ 2) - a * (dot m m * dot x y - dot m x * dot m y) := by
    dsimp [Cheeger.crossRate, dot, cross]
    ring
  rw [h, hm, hx, hmx]
  ring

private def rateX (c s : ℝ) (n i : Param) : ℝ :=
  halfMixed c s n i (normalX s) + lambdaX i * ((splitPair n).2 - c * (splitPair n).1)

private def rateY (c s : ℝ) (n i : Param) : ℝ :=
  halfMixed c s n i (normalY s) + lambdaY i * ((splitPair n).1 - c * (splitPair n).2)

private theorem cross_rates {z : Anchor} (hz : z ∈ anchors) {q : ℝ → E}
    (n i : Param) (h0 : q 0 = z.1) (hq : HasDerivAt q (across z n) 0) :
    HasDerivAt (fun t ↦ half (q t) (rotateX (q t) (q t).2) (along z i))
      (rateX (cAxis z) (sAxis z) n i) 0 ∧
    HasDerivAt (fun t ↦ half (q t) (rotateY (q t) (q t).1) (along z i))
      (rateY (cAxis z) (sAxis z) n i) 0 := by
  let N := across z n
  have dx : HasDerivAt (fun t ↦ rotateX (q t) (q t).2)
      (Cheeger.crossRate (q 0).2 (q 0).1 N.2 N.1, 0) 0 :=
    (derivCross (derivSnd hq) (derivFst hq)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Vec))
  have dy : HasDerivAt (fun t ↦ rotateY (q t) (q t).1)
      (0, Cheeger.crossRate (q 0).1 (q 0).2 N.1 N.2) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Vec)).prodMk (derivCross (derivFst hq) (derivSnd hq))
  have X := lower_rate h0 hq dx (along z i)
  have Y := lower_rate h0 hq dy (along z i)
  change HasDerivAt _ (fderiv ℝ half z.1 N (along z i) (rotateX (q 0) (q 0).2) +
    half z.1 (along z i) (Cheeger.crossRate (q 0).2 (q 0).1 N.2 N.1, 0)) 0 at X
  change HasDerivAt _ (fderiv ℝ half z.1 N (along z i) (rotateY (q 0) (q 0).1) +
    half z.1 (along z i) (0, Cheeger.crossRate (q 0).1 (q 0).2 N.1 N.2)) 0 at Y
  have zero (u : Vec) : dot u 0 = 0 := by simp [dot]
  rw [h0, (cross_normals hz).1, half_mixed hz, along_pair hz] at X
  rw [h0, (cross_normals hz).2, half_mixed hz, along_pair hz] at Y
  dsimp only at X Y
  simpa only [N, across, axial, angular_cross_rate hz.2.1 hz.1.1 hz.2.2.1,
    angular_cross_rate hz.2.1 hz.1.2 hz.2.2.2, zero, mul_zero, add_zero, zero_add,
    dot_comm z.1.2 z.1.1, rateX, rateY, cAxis, splitPair] using And.intro X Y

private theorem rates_form {c s : ℝ} (hc : |c| ≤ 1) (hs : c^2 + s^2 = 1)
    (d : ℝ) (n i j : Param) :
    1/2 * (rateX c s n i * (d * lambdaY j) + (d * lambdaY i) * rateX c s n j) +
      1/2 * ((d * lambdaX i) * rateY c s n j + rateY c s n i * (d * lambdaX j)) =
      d * bendHeight c s n i j := by
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  have hp : 2 + c ≠ 0 := by linarith
  have hm : 2 + -c ≠ 0 := by linarith
  have sq : s^2 = 1-c^2 := by linarith
  dsimp [rateX, rateY, halfMixed, normalX, normalY, lambdaX, lambdaY,
    bendHeight, nWeight, splitPair]
  field_simp [hp, hm]
  ring_nf
  rw [sq]
  ring

/-- Ambient normal variation of the angular-angular block, with constant angular slots. -/
theorem mode_height {z : Anchor} (hz : z ∈ anchors) (e : Vec) (n i j : Param) :
    fderiv ℝ (mode e) z.1 (across z n) (along z i) (along z j) =
      dot e z.2 * bendHeight (cAxis z) (sAxis z) n i j := by
  let q (t : ℝ) := z.1 + t • across z n
  have h0 : q 0 = z.1 := by simp [q]
  have hq : HasDerivAt q (across z n) 0 := by
    simpa [q] using ((hasDerivAt_id' (0 : ℝ)).smul_const (across z n)).const_add z.1
  have lab (V : E → E) (hv : ContDiffAt ℝ ∞ V z.1) (k : Param) :
      DifferentiableAt ℝ (fun t ↦ half (q t) (V (q t)) (along z k)) 0 := by
    have h := ((half_smooth_at z.1).clm_apply hv).clm_apply (contDiffAt_const (c := along z k))
    have hd := h.differentiableAt (by simp)
    rw [← h0] at hd
    exact hd.comp 0 hq.differentiableAt
  have lx (k : Param) := (lab (fun p ↦ rotateX p e) (by unfold rotateX; fun_prop) k).hasDerivAt
  have ly (k : Param) := (lab (fun p ↦ rotateY p e) (by unfold rotateY; fun_prop) k).hasDerivAt
  obtain ⟨xi, yi⟩ := cross_rates hz n i h0 hq
  obtain ⟨xj, yj⟩ := cross_rates hz n j h0 hq
  have lhs := ((mode_smooth e z.1).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hq h0.symm
  have eval := (lhs.clm_apply (hasDerivAt_const (0 : ℝ) (along z i))).clm_apply
    (hasDerivAt_const (0 : ℝ) (along z j))
  have rhs := (((xi.mul (ly j)).add ((ly i).mul xj)).const_mul (1/2 : ℝ)).add
    ((((lx i).mul yj).add (yi.mul (lx j))).const_mul (1/2 : ℝ))
  have h := eval.unique rhs
  simp only [Function.comp_apply, map_zero, add_zero, h0, (cross_along_zero hz _).1,
    (cross_along_zero hz _).2, (label_along hz e _).1, (label_along hz e _).2,
    mul_zero, zero_mul, zero_add] at h
  exact h.trans (rates_form (cAxis_abs hz) (sAxis_sq hz) _ n i j)

end Hopf.Ambient.Reduction.Auxiliary
