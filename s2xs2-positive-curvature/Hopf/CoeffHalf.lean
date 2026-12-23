import Hopf.CoeffEntries

/-!
# The normal block and its mixed variation for the half-scaled Cheeger metric
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Cheeger.Parametric Surface

private theorem down_axial {z : Anchor} (hz : z ∈ anchors) (a b : ℝ) :
    downMap 1 z.1 (axial z.2 a b) =
      axial z.2 (2 * a + cAxis z * b) (2 * b + cAxis z * a) := by
  have axis (x : Vec) (hx : dot z.2 x = 0) :
      cross (orbitAdj z.1 (axial z.2 a b)) x =
        (a * dot z.1.1 x + b * dot z.1.2 x) • z.2 := by
    have h : cross (orbitAdj z.1 (axial z.2 a b)) x =
        (a * dot z.1.1 x + b * dot z.1.2 x) • z.2 -
          dot z.2 x • (a • z.1.1 + b • z.1.2) := by
      ext <;> simp [orbitAdj, axial, add3, cross, dot] <;> ring
    simp [h, hx]
  rw [downMap_apply, one_smul]
  change (a • z.2 + cross _ z.1.1, b • z.2 + cross _ z.1.2) = _
  rw [axis _ hz.2.2.1, axis _ hz.2.2.2, hz.1.1, hz.1.2, dot_comm z.1.2 z.1.1]
  simp only [axial, cAxis, ← add_smul]
  congr 2 <;> ring

private theorem down_across {z : Anchor} (hz : z ∈ anchors) (q : Param) :
    downMap 1 z.1 (across z q) = across z ((2 + cAxis z) * q.1, (2 - cAxis z) * q.2) := by
  unfold across
  rw [down_axial hz]
  congr 1 <;> ring

/-- Invert the two normal eigenvalues of the cometric. -/
theorem primal_across {z : Anchor} (hz : z ∈ anchors) (n : Param) :
    primal 1 z.1 (across z n) =
      across z (nWeight (cAxis z) * n.1, nWeight (-cAxis z) * n.2) := by
  apply (downMap_invertible (by norm_num : (0 : ℝ) ≤ 1) z.1).inverse_apply_eq.mpr
  rw [down_across hz]
  obtain ⟨hl, hu⟩ := abs_le.mp (cAxis_abs hz)
  have hp : 2 + cAxis z ≠ 0 := by linarith
  have hm : 2 - cAxis z ≠ 0 := by linarith
  congr 1
  apply Prod.ext
  · change n.1 = (2 + cAxis z) * (1/(2 + cAxis z) * n.1)
    field_simp
  · change n.2 = (2 - cAxis z) * (1/(2 + -cAxis z) * n.2)
    rw [← sub_eq_add_neg]
    field_simp

/-- The constant factor in the metric cancels the squared length of each normal basis vector. -/
theorem half_across {z : Anchor} (hz : z ∈ anchors) (n w : Param) :
    half z.1 (across z n) (across z w) = normalPair (cAxis z) n w := by
  change 1/2 * dot6 (primal 1 z.1 (across z n)) (across z w) = _
  rw [primal_across hz]
  have pair (a b : ℝ) : dot (a • z.2) (b • z.2) = a * b := by
    change dot (scale3 a z.2) (scale3 b z.2) = _
    rw [dot_scale_right, dot_comm, dot_scale_right, hz.2.1]
    ring
  dsimp only [across, axial, dot6, normalPair]
  rw [pair, pair]
  ring

/-- Radial changes of a latitude column pair to zero with the angular slot. -/
theorem half_along_radial {z : Anchor} (hz : z ∈ anchors) (i : Param) (a b : ℝ) :
    half z.1 (along z i) (a • z.1.1, b • z.1.2) = 0 := by
  change 1/2 * metric 1 z.1 (torusVector z.1 z.2 (splitPair i).1 (splitPair i).2)
    (a • z.1.1, b • z.1.2) = 0
  rw [metric_apply, primal_torusVector (by norm_num) hz.1 hz.2.2]
  have perp (r k : ℝ) (m x : Vec) : dot (scale3 r (cross m x)) (k • x) = 0 := by
    simp [dot, scale3, cross]
    ring
  dsimp only [torusVector, dot6]
  rw [perp, perp]
  ring

private theorem down_line_rate {q : ℝ → E} {N : E} (hq : HasDerivAt q N 0) (u : E) :
    HasDerivAt (fun s ↦ downMap 1 (q s) u)
      (orbit (q 0) (orbitAdj N u) + orbit N (orbitAdj (q 0) u)) 0 := by
  have fixed {g : ℝ → Vec} {v : Vec} (hg : HasDerivAt g v 0) (a : Vec) :
      HasDerivAt (fun s ↦ cross (g s) a) (cross v a) 0 := by
    apply (derivCross hg (hasDerivAt_const (0 : ℝ) a)).congr_deriv
    simp [Cheeger.crossRate, cross]
  have hm : HasDerivAt (fun s ↦ orbitAdj (q s) u) (orbitAdj N u) 0 :=
    (fixed (derivFst hq) u.1).fun_add (fixed (derivSnd hq) u.2)
  have ho : HasDerivAt (fun s ↦ orbit (q s) (orbitAdj (q s) u))
      (orbit (q 0) (orbitAdj N u) + orbit N (orbitAdj (q 0) u)) 0 :=
    (derivCross hm (derivFst hq)).prodMk (derivCross hm (derivSnd hq))
  simpa only [downMap_apply, one_smul] using ho.const_add u

/-- Differentiate the inverse cometric pairing with both preimages fixed at the base point. -/
private theorem half_down_rate (p N u v : E) :
    fderiv ℝ half p N (downMap 1 p u) (downMap 1 p v) =
      -(1/2) * (dot (orbitAdj N u) (orbitAdj p v) + dot (orbitAdj p u) (orbitAdj N v)) := by
  let q (s : ℝ) := p + s • N
  have h0 : q 0 = p := by simp [q]
  have hq : HasDerivAt q N 0 := by
    simpa [q] using ((hasDerivAt_id' (0 : ℝ)).smul_const N).const_add p
  have hs : ContDiffAt ℝ ∞ half p :=
    (contDiffAt_const (c := (1/2 : ℝ))).smul
      (smooth_metric contDiffAt_const contDiffAt_id (by norm_num : (0 : ℝ) ≤ 1))
  have hh : HasDerivAt (fun s ↦ half (q s)) (fderiv ℝ half p N) 0 :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq h0.symm
  have rate := ((hh.clm_apply (down_line_rate hq u)).clm_apply
    (hasDerivAt_const (0 : ℝ) (downMap 1 p v)))
  have same (s : ℝ) : half (q s) (downMap 1 (q s) u) (downMap 1 p v) =
      1/2 * dot6 u (downMap 1 p v) := by
    change 1/2 * metric 1 _ _ _ = _
    rw [metric_down (by norm_num)]
  have e := rate.unique (by
    simpa only [same] using (hasDerivAt_const (0 : ℝ) (1/2 * dot6 u (downMap 1 p v))))
  have pair (a : E) : half p a (downMap 1 p v) = 1/2 * dot6 a v := by
    change 1/2 * metric 1 p a _ = _
    rw [metric_symm (by norm_num) p a, metric_down (by norm_num), dot6_comm v a]
  have add (a b : E) : dot6 (a + b) v = dot6 a v + dot6 b v := by
    rw [dot6_comm _ v, dot6_comm a v, dot6_comm b v]
    exact dot6_add_right _ _ _
  simp only [h0, map_zero, add_zero, _root_.add_apply, pair, add, orbit_adjoint] at e
  linarith

private theorem axial_moments {z : Anchor} (hz : z ∈ anchors) (a b r s A B : ℝ) :
    dot (orbitAdj (axial z.2 a b) (torusVector z.1 z.2 r s))
      (orbitAdj z.1 (axial z.2 A B)) = sAxis z * (b * s * A - a * r * B) := by
  have back (x : Vec) (hx : dot z.2 x = 0) (k l : ℝ) :
      cross (k • z.2) (scale3 l (cross z.2 x)) = (-(k * l)) • x := by
    have h : cross (k • z.2) (scale3 l (cross z.2 x)) =
        (k * l) • (dot z.2 x • z.2 - dot z.2 z.2 • x) := by
      ext <;> simp [scale3, cross, dot] <;> ring
    simp [h, hx, hz.2.1]
  have normal : orbitAdj z.1 (axial z.2 A B) = cross (A • z.1.1 + B • z.1.2) z.2 := by
    ext <;> simp [orbitAdj, axial, add3, cross] <;> ring
  have pair (k l : ℝ) : dot ((-k) • z.1.1 + (-l) • z.1.2)
      (cross (A • z.1.1 + B • z.1.2) z.2) = sAxis z * (l * A - k * B) := by
    simp [sAxis, cross, dot]
    ring
  rw [normal]
  change dot (cross (a • z.2) (scale3 r (cross z.2 z.1.1)) +
    cross (b • z.2) (scale3 s (cross z.2 z.1.2))) _ = _
  rw [back _ hz.2.2.1, back _ hz.2.2.2, pair]

/-- Ambient normal variation with the angular and normal slots held fixed. -/
theorem half_mixed {z : Anchor} (hz : z ∈ anchors) (n i w : Param) :
    fderiv ℝ half z.1 (across z n) (along z i) (across z w) =
      halfMixed (cAxis z) (sAxis z) n i w := by
  let a := i.1 / 3 + i.2
  let b := i.1 / 3 - i.2
  let q : Param := (nWeight (cAxis z) * w.1, nWeight (-cAxis z) * w.2)
  have hu : downMap 1 z.1 (torusVector z.1 z.2 a b) = along z i := by
    rw [down_torusVector 1 hz.1 hz.2.2]
    unfold along angularVector
    congr 1 <;> dsimp [a, b, splitPair] <;> ring
  have hv : downMap 1 z.1 (across z q) = across z w := by
    rw [show across z q = primal 1 z.1 (across z w) from (primal_across hz w).symm,
      down_primal (by norm_num)]
  have hvv : orbitAdj (across z n) (across z q) = 0 := by
    ext <;> simp [orbitAdj, add3, across, axial, cross] <;> ring
  rw [← hu, ← hv, half_down_rate, hvv]
  have h0 (x : Vec) : dot x 0 = 0 := by simp [dot]
  rw [h0, add_zero]
  unfold across
  rw [axial_moments hz]
  dsimp [a, b, q, halfMixed]
  ring

end Hopf.Ambient.Reduction.Auxiliary
