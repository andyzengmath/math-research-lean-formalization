import Hopf.CoeffCoords

/-!
# Angular and parameter derivatives of the signed-latitude graph
-/

noncomputable section

open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope Surface

private def splitL : Param →L[ℝ] Param where
  toFun := splitPair
  map_add' u v := by ext <;> dsimp [splitPair] <;> ring
  map_smul' r u := by ext <;> dsimp [splitPair] <;> ring
  cont := by unfold splitPair; fun_prop

private def tiltL (v : Four) : Param →L[ℝ] Param where
  toFun := graphTilt v
  map_add' i j := by ext <;> dsimp [graphTilt] <;> ring
  map_smul' r i := by ext <;> dsimp [graphTilt] <;> ring
  cont := by unfold graphTilt; fun_prop

theorem anglePoint_d {z : Anchor} (hz : z ∈ anchors) (i y : Param) :
    d i (fun q ↦ (anglePoint z q).1) y = along (anglePoint z y) i := by
  change d i (circle z ∘ splitL) y = _
  rw [d_chain ((circle_smooth z).differentiable (by simp) _) splitL.differentiableAt,
    d, splitL.fderiv]
  exact d_circle hz (splitPair i) (splitPair y)

theorem graphPoint_smooth (z : Anchor) (v : Four) :
    ContDiff ℝ ∞ (Function.uncurry (graphPoint z v)) := by
  unfold Function.uncurry graphPoint anglePoint circle advance splitPair graphTilt
  fun_prop

theorem graphPoint_unit {z : Anchor} (hz : z ∈ anchors) (v : Four) (s : ℝ) (y : Param) :
    unitSphereProduct (graphPoint z v s y) := by
  have unit (x : Vec) (hx : dot x x = 1) (hp : dot z.2 x = 0) (t : ℝ) :
      let w := Real.cos t • x + Real.sin t • z.2
      dot w w = 1 := by
    have expand (a b : ℝ) (u : Vec) :
        dot u (a • x + b • z.2) = a * dot u x + b * dot u z.2 := by
      simp [dot]
      ring
    dsimp only
    rw [expand, dot_comm _ x, expand, dot_comm (Real.cos t • x + Real.sin t • z.2) z.2, expand,
      dot_comm x z.2, hp, hx, hz.2.1]
    linarith [Real.sin_sq_add_cos_sq t]
  have ha := anglePoint_mem hz y
  exact ⟨unit _ ha.1.1 ha.2.2.1 _, unit _ ha.1.2 ha.2.2.2 _⟩

theorem graphPoint_initial_d {z : Anchor} (hz : z ∈ anchors) (v : Four) (i y : Param) :
    d i (graphPoint z v 0) y = along (anglePoint z y) i := by
  rw [show graphPoint z v 0 = _ from funext (graphPoint_initial z v)]
  exact anglePoint_d hz i y

private abbrev formU := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp splitL
private abbrev formV := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp splitL

private def sphereComp (m x : Vec) (A B : Param →L[ℝ] ℝ) (s : ℝ) (y : Param) : Vec :=
  Real.cos (s * B y) • advance m x (A y) + Real.sin (s * B y) • m

private def turn (m x : Vec) (a : ℝ) : Vec :=
  (-Real.sin a) • x + Real.cos a • cross m x

private theorem longitude_deriv (m x : Vec) (a : ℝ) :
    HasDerivAt (advance m x) (turn m x a) a :=
  ((Real.hasDerivAt_cos a).smul_const x).add ((Real.hasDerivAt_sin a).smul_const _)

private theorem turn_deriv (m x : Vec) (a : ℝ) :
    HasDerivAt (turn m x) (-advance m x a) a := by
  unfold turn
  simpa [advance, neg_add_rev, add_comm, Pi.neg_def, Pi.add_def] using
    (((Real.hasDerivAt_sin a).neg.smul_const x).add ((Real.hasDerivAt_cos a).smul_const
      (cross m x)))

private def sphereColumn (m x : Vec) (A B : Param →L[ℝ] ℝ) (s : ℝ) (i y : Param) : Vec :=
  Real.cos (s * B y) • (A i • turn m x (A y)) +
    (-Real.sin (s * B y) * (s * B i)) • advance m x (A y) +
    (Real.cos (s * B y) * (s * B i)) • m

private theorem sphereComp_d (m x : Vec) (A B : Param →L[ℝ] ℝ) (s : ℝ) (i y : Param) :
    d i (sphereComp m x A B s) y = sphereColumn m x A B s i y := by
  have ht := (B.hasFDerivAt (x := y)).const_mul s
  have ha := (longitude_deriv m x (A y)).hasFDerivAt.comp y A.hasFDerivAt
  have h := (ht.cos.smul ha).add (ht.sin.smul_const m)
  exact (DFunLike.congr_fun h.fderiv i).trans (by simp [sphereColumn])

private theorem pair_d {f g : Param → Vec} {y : Param} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Param) :
    d i (fun q ↦ (f q, g q)) y = (d i f y, d i g y) :=
  DFunLike.congr_fun (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv i

private theorem sphereComp_diff (m x : Vec) (A B : Param →L[ℝ] ℝ) (s : ℝ) (y : Param) :
    DifferentiableAt ℝ (sphereComp m x A B s) y := by
  unfold sphereComp advance
  fun_prop

private theorem graph_d_all (z : Anchor) (v : Four) (s : ℝ) (i y : Param) :
    d i (graphPoint z v s) y =
      (sphereColumn z.2 z.1.1 formU (formU.comp (tiltL v)) s i y,
       sphereColumn z.2 z.1.2 formV (formV.comp (tiltL v)) s i y) := by
  change d i (fun q ↦ (sphereComp _ z.1.1 formU (formU.comp (tiltL v)) s q,
    sphereComp _ z.1.2 formV (formV.comp (tiltL v)) s q)) y = _
  rw [pair_d (sphereComp_diff ..) (sphereComp_diff ..), sphereComp_d, sphereComp_d]

theorem graphPoint_d (z : Anchor) (v : Four) (s : ℝ) (i : Param) :
    d i (graphPoint z v s) 0 = graphColumn z v s i := by
  rw [graph_d_all]
  simp [sphereColumn, turn, graphColumn, along, across, axial, angularVector, torusVector,
    smul_smul, Prod.smul_mk]
  exact ⟨rfl, rfl⟩

private theorem sphereColumn_diff (m x : Vec) (A B : Param →L[ℝ] ℝ) (s : ℝ) (j y : Param) :
    DifferentiableAt ℝ (sphereColumn m x A B s j) y := by
  unfold sphereColumn turn advance
  fun_prop

private theorem sphereColumn_d (m x : Vec) (A B : Param →L[ℝ] ℝ) (s : ℝ) (i j : Param) :
    d i (sphereColumn m x A B s j) 0 =
      -(A i * A j + (s * B i) * (s * B j)) • x := by
  have ht := (B.hasFDerivAt (x := 0)).const_mul s
  have ha := (longitude_deriv m x (A 0)).hasFDerivAt.comp 0 A.hasFDerivAt
  have hu := (turn_deriv m x (A 0)).hasFDerivAt.comp 0 A.hasFDerivAt
  have h := ((ht.cos.smul (hu.const_smul (A j))).add
    ((ht.sin.neg.mul_const (s * B j)).smul ha)).add ((ht.cos.mul_const (s * B j)).smul_const m)
  apply (DFunLike.congr_fun h.fderiv i).trans
  simp [advance, smul_smul]
  module

theorem graphPoint_dd {z : Anchor} (hz : z ∈ anchors) (v : Four) (s : ℝ) (i j : Param) :
    proj z.1 (d i (d j (graphPoint z v s)) 0) = 0 := by
  rw [show d j (graphPoint z v s) = _ from funext (graph_d_all z v s j),
    pair_d (sphereColumn_diff ..) (sphereColumn_diff ..), sphereColumn_d, sphereColumn_d,
    proj_apply, sub_eq_zero]
  change _ = (dot z.1.1 (scale3 _ z.1.1) • z.1.1, dot z.1.2 (scale3 _ z.1.2) • z.1.2)
  rw [dot_scale_right, dot_scale_right, hz.1.1, hz.1.2, mul_one, mul_one]

private theorem sphereComp_rate (m x : Vec) (A B : Param →L[ℝ] ℝ) (y : Param) :
    HasDerivAt (fun s ↦ sphereComp m x A B s y) (B y • m) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).mul_const (B y)
  simpa [sphereComp, Pi.add_def] using
    (ht.cos.smul_const (advance m x (A y))).add (ht.sin.smul_const m)

theorem graphPoint_rate (z : Anchor) (v : Four) (y : Param) :
    HasDerivAt (fun s ↦ graphPoint z v s y) (across z (graphTilt v y)) 0 :=
  (sphereComp_rate z.2 z.1.1 formU (formU.comp (tiltL v)) y).prodMk
    (sphereComp_rate z.2 z.1.2 formV (formV.comp (tiltL v)) y)

private theorem sphereColumn_rate (m x : Vec) (A B : Param →L[ℝ] ℝ) (i y : Param) :
    HasDerivAt (fun s ↦ sphereColumn m x A B s i y) (B i • m) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).mul_const (B y)
  have hi := (hasDerivAt_id' (0 : ℝ)).mul_const (B i)
  simpa [sphereColumn, Pi.add_def, Pi.neg_def] using
    (((ht.cos.smul_const (A i • turn m x (A y))).add
      ((ht.sin.neg.mul hi).smul_const (advance m x (A y)))).add
      ((ht.cos.mul hi).smul_const m))

theorem graphPoint_d_rate (z : Anchor) (v : Four) (i y : Param) :
    HasDerivAt (fun s ↦ d i (graphPoint z v s) y) (across z (graphTilt v i)) 0 := by
  simp_rw [graph_d_all]
  exact (sphereColumn_rate z.2 z.1.1 formU (formU.comp (tiltL v)) i y).prodMk
    (sphereColumn_rate z.2 z.1.2 formV (formV.comp (tiltL v)) i y)

end Hopf.Ambient.Reduction.Auxiliary
