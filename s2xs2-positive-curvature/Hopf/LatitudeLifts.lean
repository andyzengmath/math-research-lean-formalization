import Hopf.LatitudeTranslation
import Hopf.LatitudeRegion

/-!
# Independence of the angular representatives
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (hor)

variable {a : Param}

private theorem period_fderiv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {v : X}
    (h : Function.Periodic f v) : Function.Periodic (fderiv ℝ f) v := by
  intro z
  rw [← fderiv_comp_add_right (f := f) v, funext h]

/-- Every ambient form has the same two periods in this parametrization. -/
theorem periodic_pull (A : E → Form) : periodic (pull A) := by
  have hp {p : Param} (h : Function.Periodic chart (hor p)) :
      Function.Periodic (pull A) (hor p) := by
    intro y
    simp only [pull, h y, period_fderiv h y]
  constructor <;> apply hp <;> intro y <;>
    simp [chart, hor, latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem periodic_coeff {B : Normal.Tensor} (h : Function.Periodic B (hor a)) :
    Function.Periodic (Normal.coeff B) a := by
  intro x
  simp only [Normal.coeff, map_add, h (hor x), period_fderiv h (hor x),
    period_fderiv (period_fderiv h) (hor x)]

theorem periodic_J {g : Param → Normal.Data} {f : Param → Param}
    (hg : Function.Periodic g a) (hf : Function.Periodic f a) :
    Function.Periodic (Normal.J g f) a := by
  have one (i : Param) : Function.Periodic (d i f) a := by
    intro x
    exact DFunLike.congr_fun (period_fderiv hf x) i
  have two (i j : Param) : Function.Periodic (d i (d j f)) a := by
    intro x
    exact DFunLike.congr_fun (period_fderiv (one j) x) i
  intro x
  simp only [Normal.J, Normal.columns, Normal.jacobi, hg x, hf x, one _ x, two _ _ x]

/-- Both rotations and the three commutators descend to the angular torus. -/
theorem commutator_periods (t : ℝ) (k : AngleRotation) (v : Normal.Motion)
    (ha : a = (2 * Real.pi, 0) ∨ a = (0, 2 * Real.pi)) :
    let f := rotationField k
    let g := Normal.coeff (M t)
    Function.Periodic f a ∧ Function.Periodic (Normal.T g f) a ∧
      Function.Periodic (Normal.slope ∘ f) a ∧
      Function.Periodic (fun x ↦ Normal.comm (Normal.J g f) x v) a := by
  have hp : Function.Periodic (M t) (hor a) := by
    rcases ha with rfl | rfl
    · exact (periodic_pull (baseForm t)).1
    · exact (periodic_pull (baseForm t)).2
  have hf : Function.Periodic (rotationField k) a := by
    intro x
    rcases ha with rfl | rfl <;> cases k <;>
      simp [rotationField, AngleRotation.value, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hg := periodic_coeff hp
  exact ⟨hf, Normal.T_periodic hg hf, Normal.slope_periodic hf,
    Normal.comm_periodic (periodic_J hg hf) v⟩

end Hopf.Ambient.Latitude
