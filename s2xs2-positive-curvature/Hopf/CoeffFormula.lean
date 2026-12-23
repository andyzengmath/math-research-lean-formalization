import Hopf.CoeffJet
import Hopf.CoeffPaths
import Hopf.CoeffDivisor
import Hopf.CoeffQuotient

/-!
# The two interior Schur coefficients in the original normalizations
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

attribute [local irreducible] rayCoeff schur twoBlocks

/-- The motion is the same for the fixed-area numerator and for ordinary
curvature to the order used in the minimum. -/
theorem wulle_ray (z : Axes) :
    rayCoeff (fixedArea wulle) z =
      twoBlocks (cAxis z.val) (sAxis z.val) (dot eA z.val.2) (dot eB z.val.2) := by
  funext v
  rw [wulle_path.ray_fixed,wulle_modes.ray]

/-- The antipode on the first sphere reverses the second normal amplitude.
The divisor in the definition of the direct scalar contributes the factor 1/3. -/
theorem direct_ray (z : Axes) :
    rayCoeff (third direct) z = fun v ↦
      twoBlocks (cAxis z.val) (sAxis z.val) (6*dot eA z.val.2) (-6*dot eB z.val.2) v / 3 := by
  funext v
  rw [ray_third,direct_modes.ray]

theorem wulle_formula : WulleFormula := by
  obtain ⟨b,hb,hv⟩ := wulle_regular.radius
  refine ⟨b,hb,?_⟩
  intro z hi
  have hs := ray_minimum hb (wulle_regular.fixed hv hb.size).1
    (wulle_path.first_fixed hv hb.size) z hi
  rw [wulle_ray] at hs
  obtain ⟨ha,hb'⟩ := wulle_projection_lengths z.property
  dsimp only
  rw [ha,hb']
  refine (hs.unique (twoBlocks_least hi (sAxis_sq z.property) _ _)).trans ?_
  ring

theorem li_petersen_formula : LiPetersenFormula := by
  obtain ⟨b,hb,hv⟩ := direct_regular.radius
  refine ⟨b,hb,?_⟩
  intro z hi
  have hs := ray_minimum hb (direct_regular.divided hv).1
    (direct_path.first_third hv hb.size) z hi
  rw [direct_ray] at hs
  have he := twoBlocks_least hi (sAxis_sq z.property) (6*dot eA z.val.2) (-6*dot eB z.val.2)
  refine (hs.unique (divided_least he)).trans ?_
  simp only [paired,directWeight,wulleWeight,div_eq_mul_inv,mul_inv_rev]
  ring

end Hopf.Ambient.Reduction.Auxiliary
