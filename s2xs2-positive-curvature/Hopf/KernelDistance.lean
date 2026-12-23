import Hopf.Analysis

/-!
# Distance to the kernel near a surjective linear map

A single constant controls the size of corrections into the kernels of nearby linear maps.
-/

namespace Hopf.Ambient.Deformation

open Filter
open scoped Topology ContDiff

/-- Near a surjective map, surjectivity persists and the residual controls kernel distance. -/
theorem kernel_distance {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] {D : X →L[ℝ] Y} (hd : Function.Surjective D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : X →L[ℝ] Y in 𝓝 D, Function.Surjective A ∧
      ∀ w : X, ∃ v : X, A v = 0 ∧ ‖w - v‖ ≤ C * ‖A w‖ := by
  obtain ⟨l, hl⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  let B : Y →L[ℝ] X := l.toContinuousLinearMap
  have inv (y : Y) : D (B y) = y := LinearMap.congr_fun hl y
  let M : ℝ := max 1 ‖B‖
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : ContinuousAt (fun A : X →L[ℝ] Y ↦ ‖A - D‖ * ‖B‖) D :=
    (continuousAt_id.sub continuousAt_const).norm.mul continuousAt_const
  have center : ‖D - D‖ * ‖B‖ < 1 / 2 := by norm_num
  refine ⟨2 * M, mul_pos (by norm_num) hM, ?_⟩
  filter_upwards [hc.eventually_lt continuousAt_const center] with A hA
  have lower (y : Y) : ‖y‖ ≤ 2 * ‖A (B y)‖ := by
    have err : ‖A (B y) - y‖ ≤ (1 / 2) * ‖y‖ := calc
      ‖A (B y) - y‖ = ‖(A - D) (B y)‖ := by
        change ‖A (B y) - y‖ = ‖A (B y) - D (B y)‖
        rw [inv]
      _ ≤ ‖A - D‖ * ‖B y‖ := (A - D).le_opNorm _
      _ ≤ ‖A - D‖ * (‖B‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm y) (norm_nonneg _)
      _ = (‖A - D‖ * ‖B‖) * ‖y‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) * ‖y‖ := mul_le_mul_of_nonneg_right hA.le (norm_nonneg _)
    rw [norm_sub_rev] at err
    linarith only [norm_sub_norm_le y (A (B y)), err]
  let T := A.toLinearMap.comp B.toLinearMap
  have onto : Function.Surjective T := by
    apply LinearMap.surjective_of_injective
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    change A (B y) = 0 at hy
    have h := lower y
    rw [hy, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  constructor
  · intro y
    obtain ⟨u, hu⟩ := onto y
    exact ⟨B u, hu⟩
  · intro w
    obtain ⟨y, hy⟩ := onto (A w)
    change A (B y) = A w at hy
    refine ⟨w - B y, by rw [map_sub, hy, sub_self], ?_⟩
    rw [sub_sub_cancel]
    calc
      ‖B y‖ ≤ ‖B‖ * ‖y‖ := B.le_opNorm y
      _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ M * (2 * ‖A (B y)‖) := mul_le_mul_of_nonneg_left (lower y) hM.le
      _ = 2 * M * ‖A w‖ := by rw [hy]; ring

end Hopf.Ambient.Deformation
