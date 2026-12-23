import Hopf.CoeffShape

/-!
# The normal pairings in the two-variable Gauss formula
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

def shapePair (c s a b : ℝ) (i j n : Param) : ℝ :=
  a * shapeEntry c s i j n + b * shapeEntry (-c) (-s) i j n.swap

def raisedShape (c s a b : ℝ) (i j : Param) : Param :=
  ((2+c) * shapePair c s a b i j eU, (2-c) * shapePair c s a b i j eV)

def tiltPair (c s : ℝ) (v : Four) (i j n : Param) : ℝ :=
  connectionEntry c s i (graphTilt v j) n + connectionEntry c s j (graphTilt v i) n

/-- After lowering the accelerations, the mixed term uses both connection slots.
Both normal components come from a single pair of metric perturbations. -/
def jetBend (c s a b : ℝ) (v : Four) : ℝ :=
  let r := raisedShape c s a b
  let q := shapePair c s a b
  let t := tiltPair c s v
  q eU eV (r eU eV) - q eU eU (r eV eV) +
  2 * t eU eV (r eU eV) - t eV eV (r eU eU) - t eU eU (r eV eV)

theorem normalPair_shape {c : ℝ} (hc : |c| ≤ 1) (s a b : ℝ) (i j n : Param) :
    normalPair c (raisedShape c s a b i j) n = shapePair c s a b i j n := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  have hp : 2 + c ≠ 0 := by linarith
  have hm : 2 - c ≠ 0 := by linarith
  have h (u v : ℝ) :
      normalPair c ((2+c)*u,(2-c)*v) n = u*n.1 + v*n.2 := by
    dsimp only [normalPair,nWeight]
    rw [← sub_eq_add_neg]
    field_simp
  rw [raisedShape,h]
  simp only [shapePair,shapeEntry,Prod.fst_swap,Prod.snd_swap,eU,eV]
  ring

end Hopf.Ambient.Reduction.Auxiliary
