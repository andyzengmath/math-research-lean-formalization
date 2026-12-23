import Hopf.SurfaceMoving
import Hopf.SurfacePull
import Hopf.SurfaceCurl

/-!
# The shear velocity at every point of the moving surface

The angular derivative of the rotation rate contributes the extra
generator in each differentiated column.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

def radiusSq (x : Param) (w : Param → Param) (q : Param) : ℝ :=
  Real.cos (q.1 * (w x).1) ^ 2

def rotationSpeed (x : Param) (Y : Param → E) (y : Param) : E :=
  (-offset x y) • L (Y y)

theorem smooth_radius (x : Param) (w : Param → Param) (q : Param) :
    ContDiffAt ℝ ∞ (radiusSq x w) q := by
  unfold radiusSq
  fun_prop

theorem d_radius (x : Param) (w : Param → Param) (a : Param) : d a (radiusSq x w) 0 = 0 := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param))).mul_const (w x).1).cos.pow 2
  exact (DFunLike.congr_fun h.fderiv a).trans (by simp)

theorem smooth_rotationSpeed {Y : Param → E} {y : Param}
    (hs : ContDiffAt ℝ ∞ Y y) (x : Param) : ContDiffAt ℝ ∞ (rotationSpeed x Y) y :=
  (smooth_offset x y).neg.smul (smooth_L hs)

theorem d_rotationSpeed {Y : Param → E} {y : Param}
    (hs : DifferentiableAt ℝ Y y) (x i : Param) :
    d i (rotationSpeed x Y) y =
      (-offset x y) • L (d i Y y) + (-i.1) • L (Y y) := by
  have e := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub_const x.1).neg
  have h := e.fun_smul (generator.hasFDerivAt.comp y hs.hasFDerivAt)
  exact (DFunLike.congr_fun h.fderiv i).trans (by simp [d, offset])

variable {w : Param → Param}

theorem partialV {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Param → G} {q : Param} (h : DifferentiableAt ℝ F q) :
    d eV F q = deriv (fun r ↦ F (q.1, r)) q.2 :=
  (h.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).hasDerivAt.deriv.symm

private theorem spin_line (p : E) (a b r : ℝ) :
    deriv (fun z : ℝ ↦ spin (-(z * a * b)) p) r =
      a • ((-b) • L (spin (-(r * a * b)) p)) := by
  have h : HasDerivAt (fun z : ℝ ↦ -(z * a * b)) (a * -b) r := by
    rw [mul_neg, ← one_mul a]
    exact (((hasDerivAt_id' r).mul_const (1*a)).mul_const b).neg.congr_deriv (by simp)
  rw [smul_smul]
  exact ((spin_hasDerivAt (-(r * a * b)) p).scomp r h).deriv

theorem d_turn (x : Param) (hw : ContDiff ℝ ∞ w) (q y : Param) :
    d eV (fun p ↦ moving x w p y) q =
      radiusSq x w q • rotationSpeed x (moving x w q) y := by
  have sm : DifferentiableAt ℝ (fun p ↦ moving x w p y) q :=
    ((moving_smooth x hw).comp (f := fun p ↦ (p,y))
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q
  rw [partialV sm]
  exact spin_line (displaced w q y) (radiusSq x w q) (offset x y) q.2

theorem d_turn_column (x : Param) (hw : ContDiff ℝ ∞ w) (q i y : Param) :
    d eV (fun p ↦ d i (moving x w p) y) q =
      radiusSq x w q • d i (rotationSpeed x (moving x w q)) y := by
  have h := (moving_smooth x hw).contDiffAt (x := (q,y))
  rw [d_swap h]
  simp only [d_turn x hw]
  have hs := smooth_rotationSpeed (y := y) (moving_slice_smooth x hw q).contDiffAt x
  exact DFunLike.congr_fun ((hs.differentiableAt (by simp)).hasFDerivAt.const_smul
    (radiusSq x w q)).fderiv i

theorem dd_rotation_center (x i j : Param) :
    d i (d j (rotationSpeed x belt)) x =
      (-i.1) • L (d j belt x) + (-j.1) • L (d i belt x) := by
  have e : d j (rotationSpeed x belt) = fun y ↦
      rotationSpeed x (d j belt) y + (-j.1) • orbitBelt y := by
    funext y
    exact d_rotationSpeed ((smooth_belt_at y).differentiableAt (by simp)) x j
  have hd := smooth_d (smooth_belt_at x) j
  have a := (smooth_rotationSpeed hd x).differentiableAt (by simp)
  have b := ((smooth_orbitBelt x).differentiableAt (by simp)).hasFDerivAt.const_smul (-j.1)
  rw [e]
  apply (DFunLike.congr_fun (a.hasFDerivAt.add b).fderiv i).trans
  change d i (rotationSpeed x (d j belt)) x + (-j.1) • d i orbitBelt x = _
  rw [d_rotationSpeed (hd.differentiableAt (by simp)), d_orbit]
  simp [offset]

end Hopf.Ambient.Surface
