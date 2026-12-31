module

public import GlobalResolutions.MCChartJoint
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

@[expose] public section

/-!
# Finite coordinates of smooth relative forms

Finitely many scalar forms have a common smooth extension near each
parameter and simplex point. The linear isometry for products of
alternating maps assembles their values into a vector-valued form.
-/

open Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {p k n : ℕ}

section Products

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem joint_pi_iff (u : P → ↥(ordered p) → ι → V) :
    Joint 𝓘(ℝ, ι → V) u ↔ ∀ j, Joint 𝓘(ℝ, V) (fun x t => u x t j) := by
  constructor
  · intro h j
    exact h.comp (ContinuousLinearMap.proj j : (ι → V) →L[ℝ] V).contDiff.contMDiff
  · intro h x t
    choose W g ho hm hg he using fun j => h j x t
    refine ⟨⋂ j, W j, fun z j => g j z, isOpen_iInter_of_finite ho, mem_iInter.mpr hm, ?_, ?_⟩
    · exact contMDiffOn_iff_contDiffOn.mpr (contDiffOn_pi.mpr fun j =>
        (contMDiffOn_iff_contDiffOn.mp (hg j)).mono (iInter_subset W j))
    · exact fun y s hys => funext fun j => he j y s (mem_iInter.mp hys j)

theorem chartJoint_pi_iff (J : ModelWithCorners ℝ D K) (u : M → ↥(ordered p) → ι → V) :
    ChartJoint J 𝓘(ℝ, ι → V) u ↔ ∀ j, ChartJoint J 𝓘(ℝ, V) (fun x t => u x t j) := by
  constructor
  · intro h j
    exact h.comp (ContinuousLinearMap.proj j : (ι → V) →L[ℝ] V).contDiff.contMDiff
  · intro h x
    choose U ho hm hu using fun j => h j x
    refine ⟨⋂ j, U j, isOpen_iInter_of_finite ho, mem_iInter.mpr hm, (joint_pi_iff _).mpr ?_⟩
    intro j
    exact (hu j).change (SmoothParameter.restrict
      (inter_subset_inter_right _ (iInter_subset U j)))

end Products

theorem joint_alternating_pi_iff
    (b : Fin n → ↥P → ↥(ordered p) → (Fin k → Times p) → ℝ) :
    (∀ j, ∃ F : ↥P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
      Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b j x t v) ↔
    ∃ H : ↥P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ),
      Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) H ∧
      ∀ x t v j, H x t v j = b j x t v := by
  let e := ContinuousAlternatingMap.piLIE ℝ (Times p) (ι := Fin k) (F := fun _ : Fin n => ℝ)
  constructor
  · intro h
    choose F hF he using h
    have hs := (joint_pi_iff (fun x t j => F j x t)).mpr hF
    exact ⟨_, hs.comp e.contDiff.contMDiff, fun x t v j => he j x t v⟩
  · rintro ⟨H, hH, he⟩ j
    have hs := (joint_pi_iff _).mp (hH.comp e.symm.contDiff.contMDiff)
    exact ⟨_, hs j, fun x t v => he x t v j⟩

theorem chartJoint_alternating_pi_iff (J : ModelWithCorners ℝ D K)
    (b : Fin n → M → ↥(ordered p) → (Fin k → Times p) → ℝ) :
    (∀ j, ∃ F : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
      ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b j x t v) ↔
    ∃ H : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ),
      ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) H ∧
      ∀ x t v j, H x t v j = b j x t v := by
  let e := ContinuousAlternatingMap.piLIE ℝ (Times p) (ι := Fin k) (F := fun _ : Fin n => ℝ)
  constructor
  · intro h
    choose F hF he using h
    have hs := (chartJoint_pi_iff J (fun x t j => F j x t)).mpr hF
    exact ⟨_, hs.comp e.contDiff.contMDiff, fun x t v j => he j x t v⟩
  · rintro ⟨H, hH, he⟩ j
    have hs := (chartJoint_pi_iff J _).mp (hH.comp e.symm.contDiff.contMDiff)
    exact ⟨_, hs j, fun x t v => he x t v j⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
