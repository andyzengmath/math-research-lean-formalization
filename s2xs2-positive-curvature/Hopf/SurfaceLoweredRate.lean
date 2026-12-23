import Hopf.SurfaceAltitude

/-!
# The angular components of the shear acceleration
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] perturb lowerL

/-- The two infinitesimal changes of the columns and the first metric derivative. -/
def loweredRate (t : ℝ) (x i j : Param) (n : E) : ℝ :=
  -i.1 * lowerL t (belt x) (d j belt x) n -
    j.1 * lowerL t (belt x) (d i belt x) n -
    fderiv ℝ (perturb t) (belt x) n (d i belt x) (d j belt x) / 2

theorem loweredRate_symm (t : ℝ) (x i j : Param) (n : E) :
    loweredRate t x i j n = loweredRate t x j i n := by
  rw [loweredRate, loweredRate, perturb_symm t x n]
  ring

theorem loweredRate_uu (t : ℝ) (x : Param) (n : E) :
    loweredRate t x eU eU n = t^2 * shapeX angleW (fun _ ↦ altitude n) x := by
  rw [loweredRate, lowerL_altitude t x eU n, perturb_altitude t x n,
    perturb_uu t (fun _ ↦ altitude n) x, show eU.1 = 1 from rfl]
  ring

theorem loweredRate_uv (t : ℝ) (x : Param) (n : E) :
    loweredRate t x eU eV n = t^2 * shapeY angleW (fun _ ↦ altitude n) x := by
  rw [loweredRate, lowerL_altitude t x eV n, perturb_altitude t x n,
    perturb_uv t (fun _ ↦ altitude n) x, show eU.1 = 1 from rfl, show eV.1 = 0 from rfl]
  ring

theorem loweredRate_vv (t : ℝ) (x : Param) (n : E) :
    loweredRate t x eV eV n = t^2 * shapeZ angleW (fun _ ↦ altitude n) x := by
  rw [loweredRate, perturb_altitude t x n,
    perturb_vv t (fun _ ↦ altitude n) x, show eV.1 = 0 from rfl]
  ring

theorem loweredRate_time (t : ℝ) (x i j : Param) (n : E)
    (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
    loweredRate t x i j n = t^2 * loweredRate 1 x i j n := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  all_goals
    simp only [loweredRate_symm _ _ eV eU, loweredRate_uu, loweredRate_uv, loweredRate_vv,
      one_pow, one_mul]

end Hopf.Ambient.Surface
