import Hopf.TubeBasic
import Hopf.CheegerCalculus

/-!
# A smooth local inverse in ambient coordinates
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Hopf.Ambient.Reduction

variable {X Y P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace P]

/-- Recover local parameters smoothly from ambient coordinates on a locally open image. -/
theorem smooth_recovery {a : X} {f : X → P} {H : P → Y}
    (hs : Tube.SmoothNear (H ∘ f) a) (hi : Function.Injective (fderiv ℝ (H ∘ f) a))
    (ho : 𝓝 (f a) ≤ Filter.map f (𝓝 a)) :
    ∃ R : Y → X, Tube.SmoothNear R (H (f a)) ∧
      (∀ᶠ b in 𝓝 a, R (H (f b)) = b) ∧ (∀ᶠ p in 𝓝 (f a), f (R (H p)) = p) := by
  let D := fderiv ℝ (H ∘ f) a
  obtain ⟨l, hl⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L : Y →L[ℝ] X := l.toContinuousLinearMap
  let G := L ∘ (H ∘ f)
  let I := ContinuousLinearEquiv.refl ℝ X
  have hd : HasFDerivAt G I.toContinuousLinearMap a := by
    have eq : L.comp D = I.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp a (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hg : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ G b :=
    hs.mono fun b h ↦ L.contDiff.contDiffAt.comp b h
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hg.self_of_nhds.toOpenPartialHomeomorph G hd hn
  have he : a ∈ e.source := hg.self_of_nhds.mem_toOpenPartialHomeomorph_source hd hn
  let R (y : Y) := e.symm (L y)
  have left : ∀ᶠ b in 𝓝 a, R (H (f b)) = b := e.eventually_left_inverse he
  refine ⟨R, ?_, left, ?_⟩
  · have hiG : (fderiv ℝ G a).IsInvertible := ⟨I, hd.fderiv.symm⟩
    have ok := (hg.self_of_nhds.continuousAt_fderiv (by simp)).eventually hiG.eventually_nhds
    have ht : Tendsto L (𝓝 (H (f a))) (𝓝 (e a)) := L.continuous.continuousAt
    have hu := (e.tendsto_symm he).comp ht
    filter_upwards [ht.eventually (e.open_target.eventually_mem (e.map_source he)),
      hu.eventually (hg.and ok)] with y hy hh
    obtain ⟨W, hw⟩ := hh.2
    have df : HasFDerivAt G W.toContinuousLinearMap (e.symm (L y)) := by
      rw [hw]
      exact (hh.1.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy df hh.1).comp y L.contDiff.contDiffAt
  · apply ho
    exact left.mono fun b h ↦ congrArg f h

end Hopf.Ambient.Reduction
