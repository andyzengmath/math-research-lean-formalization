import Hopf.TubeBasic
import Hopf.TubeCalculus

/-!
# Smooth weighted averages along radial segments
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Tube

variable {P V Y : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Integrate a weighted family along the segment from zero to the fiber coordinate. -/
def radialMean (A : P × V → Y) (g : ℝ → ℝ) (q : P × V) : Y :=
  ∫ s in (0 : ℝ)..1, g s • A (q.1, s • q.2)

section

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A single neighborhood of `(p, 0)` works for every parameter along the segment. -/
theorem eventually_contDiffAt_radial {A : P × V → Y} {p : P} (ha : SmoothNear A (p, 0)) :
    ∀ᶠ q : P × V in 𝓝 (p, 0), ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ A (q.1, s • q.2) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s _
  have hc : Continuous (fun z : (P × V) × ℝ ↦ (z.1.1, z.2 • z.1.2)) := by fun_prop
  have ht := hc.tendsto ((p, (0 : V)), s)
  simp only [smul_zero] at ht
  exact ht.eventually ha

theorem smooth_radialMean {A : P × V → Y} {g : ℝ → ℝ} {p : P}
    (ha : SmoothNear A (p, 0)) (hg : ContDiff ℝ ∞ g) :
    SmoothNear (radialMean A g) (p, 0) := by
  obtain ⟨u, hu, hopen, hp⟩ := mem_nhds_iff.mp (eventually_contDiffAt_radial ha)
  have hmean : ContDiffOn ℝ ∞ (radialMean A g) u := by
    apply ContDiffOn.parametric_intervalIntegral hopen
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    have hA := hu hq s hs
    have hrad : ContDiff ℝ ∞ (fun z : (P × V) × ℝ ↦ (z.1.1, z.2 • z.1.2)) := by fun_prop
    exact ((hg.contDiffAt.comp (q, s) contDiffAt_snd).smul
      (hA.comp (q, s) hrad.contDiffAt)).contDiffWithinAt
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact hmean.contDiffAt (hopen.mem_nhds hq)

end

variable [CompleteSpace Y]

theorem radialMean_zero (A : P × V → Y) (p : P) :
    radialMean A (fun _ ↦ 1) (p, 0) = A (p, 0) := by
  simp [radialMean, intervalIntegral.integral_const]

theorem radialMean_id_zero (A : P × V → Y) (p : P) :
    radialMean A id (p, 0) = (1 / 2 : ℝ) • A (p, 0) := by
  have h : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
    calc
      _ = (1 : ℝ) ^ 2 / 2 - 0 ^ 2 / 2 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / 2)
        · intro t _
          simpa using ((hasDerivAt_id t).pow 2).div_const 2
        · exact continuous_id.intervalIntegrable _ _
      _ = _ := by norm_num
  simp only [radialMean, id_eq, smul_zero, intervalIntegral.integral_smul_const, h]

end Hopf.Tube
