import Hopf.RemarkSections

/-!
# Differentiating the centered curvature expression
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {H : X → E → Form} {u v : X → E}

theorem smooth_area (hh : ContDiffAt ℝ ∞ (Function.uncurry H) (x,0))
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y ↦ areaSq (H y 0) (u y) (v y)) x := by
  have hA : ContDiffAt ℝ ∞ (fun y ↦ H y 0) x :=
    hh.comp x (f := fun y ↦ (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  unfold areaSq
  fun_prop

theorem smooth_symbol (hh : ContDiffAt ℝ ∞ (Function.uncurry H) (x,0))
    (hp : Positive (H x 0)) :
    ContDiffAt ℝ ∞ (fun y ↦ gamma (H y) 0) x := by
  have hA : ContDiffAt ℝ ∞ (fun y ↦ H y 0) x :=
    hh.comp x (f := fun y ↦ (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hC : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (H y) 0) x := hh.fderiv contDiffAt_const (by simp)
  exact smooth_christoffel hA hC hp.invertible

def ratio (H : E → Form) (u v : E) : ℝ :=
  curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v / areaSq (H 0) u v

theorem smooth_ratio (hh : ContDiffAt ℝ ∞ (Function.uncurry H) (x,0))
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hs : Symmetric (H x 0)) (hp : Positive (H x 0)) (hi : Independent (u x) (v x)) :
    ContDiffAt ℝ ∞ (fun y ↦ ratio (H y) (u y) (v y)) x := by
  have hA : ContDiffAt ℝ ∞ (fun y ↦ H y 0) x :=
    hh.comp x (f := fun y ↦ (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hC : ContDiffAt ℝ ∞ (Function.uncurry fun y ↦ fderiv ℝ (H y)) (x,0) := by
    have h : ContDiffAt ℝ ∞ (Function.uncurry fun y : X × E ↦ H y.1) ((x,0),0) :=
      hh.comp ((x,0),0) (f := fun p : (X × E) × E ↦ (p.1.1,p.2)) (by fun_prop)
    let p₀ : X × E := (x,0)
    exact ContDiffAt.fderiv (m := ∞) (x₀ := p₀) (f := fun p : X × E ↦ H p.1)
      (g := Prod.snd) h contDiffAt_snd (by simp)
  have hD : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (fderiv ℝ (H y)) 0) x :=
    ContDiffAt.fderiv (x₀ := x) (f := fun y ↦ fderiv ℝ (H y))
      (g := fun _ ↦ 0) hC contDiffAt_const (by simp)
  have hB := smooth_symbol hh hp
  unfold ratio
  apply ContDiffAt.div _ (smooth_area hh hu hv) (areaSq_pos _ hs hp _ _ hi).ne'
  unfold curvNum
  fun_prop

end Hopf.Ambient.Reduction.Auxiliary
