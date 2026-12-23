import Hopf.CoeffAngularMode
import Hopf.CoeffCurl

/-!
# The two-mode angular curl for the tilted torus
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary
open Surface Cheeger Deformation Slope

namespace AngularCalculation.AxialPair

private theorem partial_fraction (c : ℝ) (hc : |c| ≤ 1) :
    wulleCorrection c = (c-nWeight (-c))/8 := by
  have hd : 2-c ≠ 0 := by linarith [(abs_le.mp hc).2]
  simp only [wulleCorrection, nWeight, ← sub_eq_add_neg]
  field_simp [hd]
  ring

local macro "eval_entry" : tactic =>
  `(tactic| simp [uu, uv, vv, minusWeight, plusWeight, sinJet, cosJet, Jet.const, Jet.add,
    Jet.scale, Jet.mul, Jet.inv, Jet.linear, nWeight])

theorem uu_entry (g : AxialPair) (A P X Y : ℝ) (y : Param) :
    (g.uu A P X Y).f y = A^2 * wulleCorrection (g.C y)/6 +
      A*((1-g.C y)*nWeight (-g.C y)/6*(P*y.1+X*y.2) - g.S y*nWeight (-g.C y)*Y/6) := by
  rw [partial_fraction _ (g.bound y)]
  eval_entry
  ring

theorem uv_entry (g : AxialPair) (A P Y Q : ℝ) (y : Param) :
    (g.uv A P Y Q).f y =
      A*(g.S y^2*nWeight (g.C y)*nWeight (-g.C y)/3*(Y*y.1+Q*y.2) +
        g.S y*nWeight (g.C y)*P/4 - g.S y*nWeight (-g.C y)*Q/12) := by
  eval_entry
  ring

theorem vv_entry (g : AxialPair) (A P X : ℝ) (y : Param) :
    (g.vv A P X).f y = A*(-(1-g.C y)*nWeight (g.C y)/2*(P*y.1+X*y.2) +
        g.S y*nWeight (g.C y)*X/2) := by
  eval_entry
  ring

end AngularCalculation.AxialPair

open AngularCalculation

/-- The angular contribution is the sum of the two single-mode contributions. -/
theorem jetCurl_eq {z : Anchor} (hz : z ∈ anchors) (v : Four) (a b k : ℝ) :
    -jetCurl z v a b k / 2 =
      intrinsicPart (cAxis z) (sAxis z) a (-v.2.2.1) v.2.2.2 +
      intrinsicPart (-cAxis z) (-sAxis z) b (-v.1) v.2.1 := by
  let g := axisPair hz
  let P := v.2.1
  let X := -v.2.2.1
  let Y := v.2.2.2
  let Q := -v.1
  let UU := ((g.uu a P X Y).add (g.opposite.uu b Y Q P)).add (Jet.const k)
  let UV := (g.uv a P Y Q).add (g.opposite.uv b Y P X)
  let VV := (g.vv a P X).add (g.opposite.vv b Y Q)
  let E (i j y : Param) :=
    entryJet (cAxis (anglePoint z y)) (sAxis (anglePoint z y)) a b k v i j y
  have hu : E eU eU = UU.f := by
    funext y
    change _ = (g.uu a P X Y).f y + (g.opposite.uu b Y Q P).f y + k
    rw [AxialPair.uu_entry, AxialPair.uu_entry]
    simp [E, entryJet, angularEntry, heightEntry, bendHeight, mixedEntry, bendEntry,
      g, axisPair, AxialPair.opposite, graphTilt, eU, P, X, Y, Q]
    ring
  have hm : E eU eV = UV.f := by
    funext y
    change _ = (g.uv a P Y Q).f y + (g.opposite.uv b Y P X).f y
    rw [AxialPair.uv_entry, AxialPair.uv_entry]
    simp [E, entryJet, angularEntry, heightEntry, bendHeight, mixedEntry, bendEntry,
      g, axisPair, AxialPair.opposite, graphTilt, eU, eV, P, X, Y, Q]
    ring
  have hv : E eV eV = VV.f := by
    funext y
    change _ = (g.vv a P X).f y + (g.opposite.vv b Y Q).f y
    rw [AxialPair.vv_entry, AxialPair.vv_entry]
    simp [E, entryJet, angularEntry, heightEntry, bendHeight, mixedEntry, bendEntry,
      g, axisPair, AxialPair.opposite, graphTilt, eV, P, X, Y, Q]
    ring
  change -angularCurl (E eU eU) (E eU eV) (E eV eV) 0 / 2 = _
  rw [hu, hm, hv, angularCurl, UU.mixed, VV.mixed, UV.mixed]
  calc
    _ = -((g.uu a P X Y).dij + (g.vv a P X).dij - 2*(g.uv a P Y Q).dij)/2 +
        -((g.opposite.uu b Y Q P).dij + (g.opposite.vv b Y Q).dij -
          2*(g.opposite.uv b Y P X).dij)/2 := by dsimp only [UU, UV, VV, Jet.add, Jet.const]; ring
    _ = _ := by
      rw [AxialPair.mode_curl, AxialPair.mode_curl]
      simp [g, axisPair, AxialPair.opposite, P, X, Y, Q]

end Hopf.Ambient.Reduction.Auxiliary
