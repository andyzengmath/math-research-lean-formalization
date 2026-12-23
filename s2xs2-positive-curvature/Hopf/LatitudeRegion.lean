import Hopf.LatitudeBasis
import Hopf.NormalPeriods

/-!
# The equatorial tube and longitude periods
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (hor Space)

def radiusSq (p : V3 ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2

def visible (p : E) : Prop := 0 < radiusSq p.1 ∧ 0 < radiusSq p.2

def inside (z : Param) : Prop := |z.1| < Real.pi / 2 ∧ |z.2| < Real.pi / 2

def periodic (B : Normal.Tensor) : Prop :=
  Function.Periodic B (hor (2 * Real.pi, 0)) ∧ Function.Periodic B (hor (0, 2 * Real.pi))

theorem inside_zero : inside 0 := by simp [inside, Real.pi_pos]

theorem inside_near : ∀ᶠ y in 𝓝 (0 : Param), inside y :=
  (continuousAt_fst.abs.eventually_lt continuousAt_const inside_zero.1).and
    (continuousAt_snd.abs.eventually_lt continuousAt_const inside_zero.2)

theorem inside.cos {z : Param} (hz : inside z) : 0 < Real.cos z.1 ∧ 0 < Real.cos z.2 :=
  ⟨Real.cos_pos_of_mem_Ioo (abs_lt.mp hz.1), Real.cos_pos_of_mem_Ioo (abs_lt.mp hz.2)⟩

theorem radius_circle (u s : ℝ) :
    radiusSq (Real.cos s * Real.cos u, Real.cos s * Real.sin u, Real.sin s) =
      Real.cos s ^ 2 := by
  simp only [radiusSq, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem visible_chart {y : Space} (hy : inside y.2) : visible (chart y) := by
  simp only [visible, chart, latitude, radius_circle]
  exact ⟨sq_pos_of_pos hy.cos.1, sq_pos_of_pos hy.cos.2⟩

end Hopf.Ambient.Latitude
