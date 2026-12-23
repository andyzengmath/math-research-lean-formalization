import Hopf.CoeffEntries
import Hopf.CoeffImmersion

/-!
# Angular derivatives of the cosine and oriented sine
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {z : Anchor}

theorem d_line {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Param → X} {y : Param} (hf : DifferentiableAt ℝ f y) (i : Param) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • i)) (d i f y) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ y + t • i) i 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const i).const_add y
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

theorem diff_anglePoint (z : Anchor) (y : Param) :
    DifferentiableAt ℝ (fun q ↦ (anglePoint z q).1) y :=
  ((circle_smooth z).comp (f := splitPair)
    (by unfold splitPair; fun_prop)).differentiable (by simp) y

theorem diff_cAxis (z : Anchor) (y : Param) :
    DifferentiableAt ℝ (fun q ↦ cAxis (anglePoint z q)) y := by
  change DifferentiableAt ℝ (fun q ↦ dot (circle z (splitPair q)).1
    (circle z (splitPair q)).2) y
  have hc : ContDiff ℝ ∞ (circle z) := circle_smooth z
  have hp := hc.differentiable (by simp)
  unfold splitPair dot
  fun_prop

theorem diff_sAxis (z : Anchor) (y : Param) :
    DifferentiableAt ℝ (fun q ↦ sAxis (anglePoint z q)) y := by
  change DifferentiableAt ℝ (fun q ↦ dot (cross z.2 (circle z (splitPair q)).1)
    (circle z (splitPair q)).2) y
  have hp := (circle_smooth z).differentiable (by simp)
  unfold splitPair dot cross
  fun_prop

theorem angle_rates (hz : z ∈ anchors) (i y : Param) :
    HasDerivAt (fun t : ℝ ↦ cAxis (anglePoint z (y + t • i)))
      (2*sAxis (anglePoint z y)*i.2) 0 ∧
    HasDerivAt (fun t : ℝ ↦ sAxis (anglePoint z (y + t • i)))
      (-2*cAxis (anglePoint z y)*i.2) 0 := by
  have h := d_line (diff_anglePoint z y) i
  rw [anglePoint_d hz] at h
  have hc := derivDot (derivFst h) (derivSnd h)
  have hs := derivDot (derivCross (hasDerivAt_const (0:ℝ) z.2) (derivFst h)) (derivSnd h)
  simp only [zero_smul,add_zero] at hc hs
  let q := anglePoint z y
  have hq : q ∈ anchors := anglePoint_mem hz y
  refine ⟨hc.congr_deriv ?_, hs.congr_deriv ?_⟩
  · dsimp only [along,angularVector,torusVector,splitPair,sAxis,dot,cross,scale3]
    ring
  · have triple (m x y : Vec) (hx : dot m x = 0) (hm : dot m m = 1) :
        dot (cross m (cross m x)) y = -dot x y ∧
        dot (cross m x) (cross m y) = dot x y := by
      have a : dot (cross m (cross m x)) y = dot m x * dot m y - dot m m * dot x y := by
        dsimp [cross,dot]; ring
      have b : dot (cross m x) (cross m y) = dot m m * dot x y - dot m x * dot m y := by
        dsimp [cross,dot]; ring
      simp [a,b,hx,hm]
    have he := triple q.2 q.1.1 q.1.2 hq.2.2.1 hq.2.1
    have e :
        dot (cross 0 q.1.1 + cross q.2 (along q i).1) q.1.2 +
          dot (cross q.2 q.1.1) (along q i).2 =
        (i.1+i.2)*dot (cross q.2 (cross q.2 q.1.1)) q.1.2 +
          (i.1-i.2)*dot (cross q.2 q.1.1) (cross q.2 q.1.2) := by
      simp [along,angularVector,torusVector,splitPair,dot,cross,scale3]
      ring
    exact e.trans (by rw [he.1,he.2]; change _ = -2 * dot q.1.1 q.1.2 * i.2; ring)

end Hopf.Ambient.Reduction.Auxiliary
