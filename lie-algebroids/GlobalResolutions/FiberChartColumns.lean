module

public import GlobalResolutions.FiberFrames
public import GlobalResolutions.FiberSmooth

@[expose] public section

/-!
# Smooth columns in parameter charts
-/

open Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    (J : ModelWithCorners ℝ D K) {p k n : ℕ}

def ChartColumns (b : M → ↥(ordered p) → (Fin k → Times p) → Fin n → ℝ) : Prop :=
  ∃ H : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ),
    ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) H ∧ ∀ x t v, b x t v = H x t v

theorem chartColumns_iff_entries (b : M → ↥(ordered p) → (Fin k → Times p) → Fin n → ℝ) :
    ChartColumns J b ↔ ∀ j, ∃ F : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
      ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b x t v j := by
  rw [chartJoint_alternating_pi_iff J (fun j x t v => b x t v j)]
  constructor
  · rintro ⟨H, hH, he⟩
    exact ⟨H, hH, fun x t v j => congrFun (he x t v).symm j⟩
  · rintro ⟨H, hH, he⟩
    exact ⟨H, hH, fun x t v => (funext (he x t v)).symm⟩

theorem ChartColumns.chart {J : ModelWithCorners ℝ D K}
    {b : M → ↥(ordered p) → (Fin k → Times p) → Fin n → ℝ} (h : ChartColumns J b) (x : M) :
    ∃ V : Set D, IsOpen V ∧ extChartAt J x x ∈ V ∧
      SmoothColumns (fun y : ↥((extChartAt J x).target ∩ V) => b ((extChartAt J x).symm y.val)) := by
  obtain ⟨H, hH, he⟩ := h
  obtain ⟨V, ho, hx, hs⟩ := hH x
  exact ⟨V, ho, hx, _, hs, fun _ t v => he _ t v⟩

end GlobalResolutions.Kernel.CE.FiberForm
