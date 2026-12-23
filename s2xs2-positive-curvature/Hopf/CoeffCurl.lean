import Hopf.CoeffInduced

/-!
# Angular derivatives of the induced metric coefficient
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Field} {P Q : E → Form} {z : Anchor}

attribute [local irreducible] graphPoint

theorem smooth_rayEntry (h : Regular g) (hz : z ∈ anchors) (v : Four) (i j y : Param) :
    ContDiffAt ℝ ∞ (fun p ↦ rayEntry g z v p i j y) 0 := by
  have hj : ContDiffAt ℝ ∞
      (Function.uncurry (fun p : Param ↦ graphPoint z v p.2)) (0,y) :=
    (graphPoint_smooth z v).contDiffAt.comp (0,y)
      (f := fun q : Param × Param ↦ (q.1.2,q.2))
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  have hs (a : Param) : ContDiffAt ℝ ∞ (fun p : Param ↦ d a (graphPoint z v p.2) y) 0 :=
    (smooth_d_right hj a).comp 0 (f := fun p ↦ (p,y))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hu := hj.comp (0 : Param) (f := fun p ↦ (p,y)) (contDiffAt_id.prodMk contDiffAt_const)
  have hf := (h.smooth _ _ (graphPoint_unit hz v 0 y)).comp (0 : Param)
    (f := fun p ↦ (p.1,graphPoint z v p.2 y)) (contDiffAt_fst.prodMk hu)
  exact (hf.clm_apply (hs i)).clm_apply (hs j)

/-- The angular calculation uses the very same slope and the two constant amplitudes. -/
def jetCurl (z : Anchor) (v : Four) (a b k : ℝ) : ℝ :=
  curl eU eV (fun i j y ↦
    entryJet (cAxis (anglePoint z y)) (sAxis (anglePoint z y)) a b k v i j y) 0

theorem ModeData.curl_eq {a b k : Vec → ℝ} (h : ModeData g P Q a b k) (hz : z ∈ anchors)
    (v : Four) :
    changeCurl (rayEntry g z v) = jetCurl z v (a z.2) (b z.2) (k z.2) := by
  have he (i j y : Param) :=
    h.induced hz v i j y (smooth_rayEntry h.path.regular hz v i j y)
  unfold changeCurl jetCurl
  simp_rw [he]

end Hopf.Ambient.Reduction.Auxiliary
