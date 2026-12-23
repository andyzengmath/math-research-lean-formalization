import Hopf.CoeffAngularProfile
import Hopf.CoeffShape

/-!
# Scalar evaluation of the angular Hessian for one mode
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary
open Surface

namespace AngularCalculation.AxialPair

local macro "eval_jet" : tactic =>
  `(tactic| simp [uu, uv, vv, minusWeight, plusWeight, sinJet, cosJet, Jet.const, Jet.add,
    Jet.scale, Jet.mul, Jet.inv, Jet.linear, eU, eV, nWeight, alphaRate, correctionSecond])

private theorem vv_mixed (g : AxialPair) (A P X : ℝ) : (g.vv A P X).dij = 0 := by
  eval_jet

private theorem uv_mixed (g : AxialPair) (A P Y Q : ℝ) :
    (g.uv A P Y Q).dij = A * Y * alphaRate (g.C 0) (g.S 0) := by
  eval_jet
  ring

private theorem uu_mixed (g : AxialPair) (A P X Y : ℝ) :
    (g.uu A P X Y).dij = A^2/6 * correctionSecond (g.C 0) (g.S 0) -
      2*A*g.S 0*nWeight (-g.C 0)^2/3*X +
      A*Y/6 * (8*g.S 0*(1+g.C 0)*nWeight (-g.C 0)^3) := by
  eval_jet
  set c := g.C 0
  set s := g.S 0
  have hd : 2 + -c ≠ 0 := by linarith [(abs_le.mp (g.bound 0)).2]
  have hs : s^2 = 1-c^2 := by linarith [g.unit]
  have hs3 : s^3 = (1-c^2)*s := by rw [pow_succ, hs]
  field_simp [hd]
  ring_nf
  simp only [hs3, hs]
  ring

theorem mode_curl (g : AxialPair) (A P X Y Q : ℝ) :
    -((g.uu A P X Y).dij + (g.vv A P X).dij - 2*(g.uv A P Y Q).dij)/2 =
      intrinsicPart (g.C 0) (g.S 0) A X Y := by
  rw [uu_mixed, uv_mixed, vv_mixed]
  unfold intrinsicPart
  ring

end AngularCalculation.AxialPair
end Hopf.Ambient.Reduction.Auxiliary
