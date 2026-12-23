import Hopf.LimitSpin
import Hopf.CheegerSubmersion

/-!
# Rotation formulas for the horizontal flow
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Rotate each factor along its own great circle, then apply the common rotation.
Here w is the Euclidean representative of the initial covector. -/
def flow (t : ℝ) (p w : E) (s : ℝ) : E →L[ℝ] E :=
  (turn (spin (t • orbitAdj p w) s)).comp
    ((spin (cross p.1 w.1) s).prodMap (spin (cross p.2 w.2) s))

@[simp] theorem flow_zero (t : ℝ) (p w x : E) : flow t p w 0 x = x := by
  simp [flow, turn, spin_zero]

private theorem cross_scale (x y : Vec) (a : ℝ) :
    cross x (a • y) = a • cross x y := by
  ext <;> simp [cross] <;> ring

theorem flow_smul (t : ℝ) (p w : E) (a s : ℝ) :
    flow t p (a • w) s = flow t p w (s*a) := by
  have hm : orbitAdj p (a • w) = a • orbitAdj p w := by
    change cross p.1 (a • w.1) + cross p.2 (a • w.2) =
      a • (cross p.1 w.1 + cross p.2 w.2)
    rw [cross_scale, cross_scale, smul_add]
  unfold flow
  rw [hm, smul_comm t a, spin_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, cross_scale, spin_smul]

theorem flow_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X} {P W Y : X → E} {S : X → ℝ} (t : ℝ)
    (hp : ContDiffAt ℝ ∞ P a) (hw : ContDiffAt ℝ ∞ W a)
    (hs : ContDiffAt ℝ ∞ S a) (hy : ContDiffAt ℝ ∞ Y a) :
    ContDiffAt ℝ ∞ (fun x ↦ flow t (P x) (W x) (S x) (Y x)) a := by
  have rot {v : X → Vec} (hv : ContDiffAt ℝ ∞ v a) :
      ContDiffAt ℝ ∞ (fun x ↦ spin (v x) (S x)) a :=
    (spin_smooth.contDiffAt (x := (v a,S a))).comp a (f := fun x ↦ (v x,S x)) (hv.prodMk hs)
  have R := rot ((contDiffAt_const (c := t)).smul (smooth_moment hp hw))
  exact (R.clm_apply ((rot (smooth_cross hp.fst hw.fst)).clm_apply hy.fst)).prodMk
    (R.clm_apply ((rot (smooth_cross hp.snd hw.snd)).clm_apply hy.snd))

theorem flow_inner (t : ℝ) (p w : E) (s : ℝ) (u v : E) :
    dot6 (flow t p w s u) (flow t p w s v) = dot6 u v := by
  unfold flow
  simp only [ContinuousLinearMap.comp_apply, turn_inner (spin_rotation _ _)]
  exact congrArg₂ (· + ·) ((spin_rotation (cross p.1 w.1) s).isometry u.1 v.1)
    ((spin_rotation (cross p.2 w.2) s).isometry u.2 v.2)

theorem flow_dots (t : ℝ) (p w : E) (s : ℝ) (u : E) :
    let v := flow t p w s u
    dot v.1 v.1 = dot u.1 u.1 ∧ dot v.2 v.2 = dot u.2 u.2 := by
  have f (m x : Vec) :
      let v := spin (t • orbitAdj p w) s (spin m s x)
      dot v v = dot x x :=
    ((spin_rotation (t • orbitAdj p w) s).isometry _ _).trans ((spin_rotation m s).isometry x x)
  exact ⟨f (cross p.1 w.1) u.1, f (cross p.2 w.2) u.2⟩

theorem flow_unit (t : ℝ) (p w : E) (s : ℝ) {u : E} (hu : unitSphereProduct u) :
    unitSphereProduct (flow t p w s u) :=
  ⟨(flow_dots t p w s u).1.trans hu.1,(flow_dots t p w s u).2.trans hu.2⟩

theorem flow_moment (t : ℝ) (p w : E) (s : ℝ) :
    orbitAdj (flow t p w s p) (flow t p w s w) = orbitAdj p w := by
  let D := (spin (cross p.1 w.1) s).prodMap (spin (cross p.2 w.2) s)
  have e : orbitAdj (D p) (D w) = orbitAdj p w := by
    have h (x u : Vec) :
        cross (spin (cross x u) s x) (spin (cross x u) s u) = cross x u :=
      ((spin_rotation (cross x u) s).oriented x u).trans (spin_axis _ _)
    exact congrArg₂ (· + ·) (h p.1 w.1) (h p.2 w.2)
  exact (turn_moment (spin_rotation (t • orbitAdj p w) s) (D p) (D w)).trans
    (by rw [e, spin_smul, spin_axis])

end Hopf.Ambient.Cheeger.Parametric.Comparison
