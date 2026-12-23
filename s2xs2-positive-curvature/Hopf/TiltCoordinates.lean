import Hopf.TiltMotions

/-!
# Two tilt directions and four complementary height directions

The first sphere point and the first angular column determine the
two rotation coefficients. This choice works without dividing by the
sine of the angle between the two base points.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

/-- Heights of linear combinations of the two simultaneous rotations. -/
def tiltPair (p : E) : (ℝ × ℝ) →ₗ[ℝ] E where
  toFun w := w.1 • tiltA p + w.2 • tiltB p
  map_add' u v := by simp [add_smul,add_assoc,add_left_comm]
  map_smul' a u := by simp [smul_add,smul_smul]

private def readPair (p v : E) : ℝ × ℝ :=
  (p.1.1*v.1.1 - p.1.2.1*v.1.2.1, p.1.2.1*v.1.1 + p.1.1*v.1.2.1)

private theorem first_unit {p : E} (hp : unitSphereProduct p) (hs : zs p = 0) :
    p.1.1^2 + p.1.2.1^2 = 1 := by
  have h : p.1.2.2 = 0 := by simpa [zs,dot,eC] using hs
  simpa [dot,h,sq] using hp.1

theorem tiltPair_injective {p : E} (hp : unitSphereProduct p) (hs : zs p = 0) :
    Function.Injective (tiltPair p) := by
  have left : Function.LeftInverse (readPair p) (tiltPair p) := by
    intro w
    apply Prod.ext <;> simp [readPair,tiltPair,tiltA,tiltB]
    · linear_combination w.1 * first_unit hp hs
    · linear_combination w.2 * first_unit hp hs
  exact left.injective

/-- The two tilts and the last four coordinate vectors span all six height rates. -/
theorem tilt_decomposition {p : E} (hp : unitSphereProduct p) (hs : zs p = 0) (v : E) :
    ∃ w : ℝ × ℝ, ∃ a b c d : ℝ,
      v = tiltPair p w + a • ((0,0,1),(0,0,0)) + b • ((0,0,0),(1,0,0)) +
        c • ((0,0,0),(0,1,0)) + d • ((0,0,0),(0,0,1)) := by
  let w := readPair p v
  let q := v - tiltPair p w
  refine ⟨w,q.1.2.2,q.2.1,q.2.2.1,q.2.2.2,?_⟩
  ext <;> simp [q,w,readPair,tiltPair,tiltA,tiltB]
  · linear_combination -v.1.1 * first_unit hp hs
  · linear_combination -v.1.2.1 * first_unit hp hs

theorem tilt_pair_zero {p : E} {f : E →ₗ[ℝ] ℝ}
    (ha : f (tiltA p) = 0) (hb : f (tiltB p) = 0) (w : ℝ × ℝ) :
    f (tiltPair p w) = 0 := by
  change f (w.1 • tiltA p + w.2 • tiltB p) = _
  simp only [map_add,map_smul,ha,hb,smul_zero,zero_add]

theorem height_functional_zero {p : E} (hp : unitSphereProduct p) (hs : zs p = 0)
    {f : E →ₗ[ℝ] ℝ} (ha : f (tiltA p) = 0) (hb : f (tiltB p) = 0)
    (h₁ : f ((0,0,1),(0,0,0)) = 0) (h₂ : f ((0,0,0),(1,0,0)) = 0)
    (h₃ : f ((0,0,0),(0,1,0)) = 0) (h₄ : f ((0,0,0),(0,0,1)) = 0) (v : E) :
    f v = 0 := by
  obtain ⟨w,a,b,c,d,e⟩ := tilt_decomposition hp hs v
  rw [e]
  simp only [map_add,map_smul,tilt_pair_zero ha hb,h₁,h₂,h₃,h₄,smul_zero,zero_add]

end Hopf.Ambient.Deformation
