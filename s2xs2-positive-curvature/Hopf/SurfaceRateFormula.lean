import Hopf.SurfaceTurn
import Hopf.SurfaceRegularity

/-!
# Pullbacks under a moving longitude rotation

Differentiating in the shear first puts the Lie derivative of the
initial metric in the tangential entries. A second differentiation
then involves a single variation field along the equator.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

def onFamily (A : E → Form) (P : Family) (i j q y : Param) : ℝ :=
  A (P q y) (d i (P q) y) (d j (P q) y)

def oneForm (t : ℝ) (P : Family) (j q y : Param) : ℝ :=
  baseForm t (P q y) (L (P q y)) (d j (P q) y)

def field (P : Family) (a y : Param) : E := d a (fun q ↦ P q y) 0

attribute [local irreducible] g gForm baseForm lieForm initial

variable {A : E → Form} {P : Family} {w : Param → Param} {x y : Param}

private theorem family_slice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Param × Param → V} {q : Param} (h : ContDiffAt ℝ ∞ F (q,y)) :
    ContDiffAt ℝ ∞ (fun s ↦ F (s,y)) q :=
  h.comp q (f := fun s ↦ (s,y)) (by fun_prop)

theorem family_smooth (hp : ContDiff ℝ ∞ (Function.uncurry P)) (q y : Param) :
    ContDiffAt ℝ ∞ (fun u ↦ P u y) q := family_slice hp.contDiffAt

theorem column_smooth (hp : ContDiff ℝ ∞ (Function.uncurry P)) (i q y : Param) :
    ContDiffAt ℝ ∞ (fun u ↦ d i (P u) y) q :=
  family_slice (smooth_d_right (F := P) (p := q) (x := y) hp.contDiffAt i)

theorem onFamily_smooth (ha : ContDiffAt ℝ ∞ A (belt y))
    (hp : ContDiff ℝ ∞ (Function.uncurry P)) (hz : P 0 = belt) (i j : Param) :
    ContDiffAt ℝ ∞ (fun q ↦ onFamily A P i j q y) 0 := by
  rw [← hz] at ha
  exact ((ha.comp 0 (family_smooth hp 0 y)).clm_apply (column_smooth hp i 0 y)).clm_apply
    (column_smooth hp j 0 y)

theorem oneForm_smooth (t : ℝ) (hp : ContDiff ℝ ∞ (Function.uncurry P))
    (hz : P 0 = belt) (j y : Param) :
    ContDiffAt ℝ ∞ (fun q ↦ oneForm t P j q y) 0 := by
  have h := smooth_base_at t (belt_unit y)
  rw [← hz] at h
  exact ((h.comp 0 (family_smooth hp 0 y)).clm_apply (smooth_L (family_smooth hp 0 y))).clm_apply
    (column_smooth hp j 0 y)

theorem d_onFamily (ha : ContDiffAt ℝ ∞ A (belt y)) (hp : ContDiff ℝ ∞ (Function.uncurry P))
    (hz : P 0 = belt) (a i j : Param) :
    d a (fun q ↦ onFamily A P i j q y) 0 = pullRate A (field P a) i j y := by
  rw [← hz] at ha
  have h := (family_smooth hp 0 y).differentiableAt (by simp)
  have hd := ha.differentiableAt (by simp)
  apply (d_pair (hd.comp 0 h) ((column_smooth hp i 0 y).differentiableAt (by simp))
    ((column_smooth hp j 0 y).differentiableAt (by simp)) a).trans
  have s := hp.contDiffAt (x := (0,y))
  rw [d_chain (P := fun q ↦ P q y) hd h, d_swap s, d_swap s, Function.comp_apply, hz]
  rfl

theorem d_oneForm (t : ℝ) (hp : ContDiff ℝ ∞ (Function.uncurry P))
    (hz : P 0 = belt) (a j y : Param) :
    d a (fun q ↦ oneForm t P j q y) 0 = crossRate t (field P a) j y := by
  have ha := smooth_base_at t (belt_unit y)
  rw [← hz] at ha
  have s := family_smooth hp 0 y
  have h := s.differentiableAt (by simp)
  have hd := ha.differentiableAt (by simp)
  apply (d_pair (hd.comp 0 h) ((smooth_L s).differentiableAt (by simp))
    ((column_smooth hp j 0 y).differentiableAt (by simp)) a).trans
  rw [d_chain (P := fun q ↦ P q y) hd h, d_L h,
    d_swap (hp.contDiffAt (x := (0,y))), Function.comp_apply, hz]
  rfl

theorem field_U (x : Param) (w : Param → Param) :
    field (moving x w) eU = fun y ↦ vert (w y) :=
  funext (d_eU_moving_external x w)

theorem field_V (x : Param) (w : Param → Param) :
    field (moving x w) eV = rotationSpeed x belt :=
  funext (d_eV_moving_external x w)

end Hopf.Ambient.Surface
