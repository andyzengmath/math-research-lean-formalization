import Hopf.EquatorDistance
import Hopf.AreaScreen

/-!
# Compact parameters for the relative remainder

At scale h the time is h*k and the slope is h² times a vector b in the
unit ball. The last coordinate is the mean value parameter.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger Set Metric

abbrev SlopeData := Anchor × Four × ℝ × ℝ

def slopeRegion : Set SlopeData :=
  anchors ×ˢ closedBall (0 : Four) 1 ×ˢ closedBall (0 : ℝ) 1 ×ˢ Icc 0 1

def slopeWeight (x : SlopeData) : ℝ := tiltSq x.1 + ‖x.2.1‖^2

theorem compact_slopeRegion : IsCompact slopeRegion :=
  compact_anchors.prod ((isCompact_closedBall (0 : Four) 1).prod
    ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_Icc))

theorem continuous_slopeWeight : Continuous slopeWeight := by
  have h : Continuous tiltSq := continuous_iff_continuousAt.mpr fun z ↦
    (tilt_smooth z).continuousAt
  exact (h.comp continuous_fst).add ((continuous_snd.fst.norm).pow 2)

theorem tilt_le_one {z : Anchor} (hz : z ∈ anchors) : tiltSq z ≤ 1 := by
  have m := hz.2.1
  simp [tiltSq, eA, eB, dot, sq] at m ⊢
  linarith only [m, sq_nonneg z.2.2.2]

theorem slopeWeight_zero {x : SlopeData} (h : slopeWeight x = 0) :
    tiltSq x.1 = 0 ∧ x.2.1 = 0 := by
  obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (tilt_nonneg x.1) (sq_nonneg ‖x.2.1‖)).mp h
  exact ⟨a, norm_eq_zero.mp (sq_eq_zero_iff.mp b)⟩

theorem slope_near (x : SlopeData) (hx : x ∈ slopeRegion) :
    ∃ y ∈ slopeRegion, slopeWeight y = 0 ∧ ‖x - y‖^2 ≤ 4 * slopeWeight x := by
  rcases x with ⟨z, b, k, r⟩
  obtain ⟨q, hq, he, hd⟩ := equator_anchor (z := z) hx.1
  refine ⟨(q, 0, k, r), ⟨hq, mem_closedBall_self zero_le_one, hx.2.2⟩, ?_, ?_⟩
  · simp [slopeWeight, he]
  · have e : (z, b, k, r) - (q, (0 : Four), k, r) = (z-q, b, (0 : ℝ × ℝ)) := by simp
    rw [e, Prod.norm_def, max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]
    change max (‖z-q‖^2) (‖(b, (0 : ℝ × ℝ))‖^2) ≤ 4 * (tiltSq z + ‖b‖^2)
    rw [Prod.norm_def (b, (0 : ℝ × ℝ)), norm_zero, max_eq_left (norm_nonneg b)]
    exact max_le (by linarith [sq_nonneg ‖b‖]) (by linarith [tilt_nonneg z, sq_nonneg ‖b‖])

end Hopf.Ambient.Deformation
