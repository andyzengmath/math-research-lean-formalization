import Hopf.FlatIdentification
import Hopf.LowCurvature

/-!
# Restriction of the local estimate to the flat tori

The background computation identifies every limiting frame in LowControl.
The nearby frames in the two inequalities retain the same cutoff and the
same restriction away from the two diagonals.
-/

open Filter
open scoped Topology

namespace Hopf.Ambient
open Cheeger

attribute [local irreducible] baseValue sec scaledAt

theorem background_limit (x : Frame ℝ) :
    baseValue 0 (x.p, x.u, x.v) ≤ 0 ↔ OnTorus x := by
  have eq : baseValue 0 (x.p, x.u, x.v) = 18 * sec 0 0 x := by
    rw [baseValue]
    exact curve_zero 0 x
  rw [eq, ← background_zero_iff_torus]
  constructor
  · intro h
    exact le_antisymm (by linarith) (background_nonneg x)
  · intro h
    rw [h, mul_zero]

/-- It suffices to control the coefficients near the normalized tangent
planes of all common great-circle tori, including points over both diagonals. -/
def TorusControl : Prop :=
  ∀ x : Frame ℝ, (x.p, x.u, x.v) ∈ normalFrames → OnTorus x → ∃ M a : ℝ, 0 < M ∧ 0 < a ∧
    ∀ᶠ p : ℝ × FrameData in 𝓝 (0, (x.p, x.u, x.v)),
      0 < p.1 → p.2 ∈ normalFrames → offDiagonal p.2.1 →
        baseValue p.1 p.2 < a*p.1^4 → scaledAt M p.1 p.2

theorem torus_control_iff_low : TorusControl ↔ LowControl := by
  constructor
  · intro h z hz hnonpos
    let x : Frame ℝ := ⟨z.1, z.2.1, z.2.2, hz.1, hz.2.1, hz.2.2.1, normal_frame z hz⟩
    exact h x hz ((background_limit x).mp hnonpos)
  · intro h x hx ht
    exact h _ hx ((background_limit x).mpr ht)

theorem torus_control_iff_spatial :
    TorusControl ↔ ∃ a m δ : ℝ, Constants a m ∧ 0 < δ ∧ SpatialBounds a m δ :=
  torus_control_iff_low.trans low_control_iff_spatial

theorem theoremI_of_torus_control (h : TorusControl) : CurvatureConclusion :=
  theoremI_of_low_control (torus_control_iff_low.mp h)

end Hopf.Ambient
