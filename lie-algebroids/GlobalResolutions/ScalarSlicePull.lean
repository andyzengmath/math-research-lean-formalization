module

public import GlobalResolutions.ScalarSlice
public import GlobalResolutions.BarSimplexCharts

@[expose] public section

/-!
# Pullback of scalar forms on a closed simplex

The parameter stays fixed. Pullback along any simplex operator respects
agreement on the slice and preserves each ordinary degree.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p q : ℕ} {x : E} {i : ℤ} {U V : Forms E ℝ p}
    (σ : SimplexMap p q)

theorem pull_smooth (hu : SmoothSliceAt U x) : SmoothSliceAt (σ.pull U) x := by
  have h := hu.freeze.pullSimplex σ
  rw [← σ.changeParameter_pull] at h
  exact h.slice (Set.mem_univ (0 : ℝ))

theorem pull_congr (h : Projected.EqOnSlice x U V) :
    Projected.EqOnSlice x (σ.pull U) (σ.pull V) := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [SimplexMap.pull_apply, SimplexMap.pull_apply, formComponent, formComponent]
  split
  · rw [h _ _ (σ.mapsTo_ordered ht)]
  · rfl

theorem pull_pure (hu : PureAt x i U) : PureAt x i (σ.pull U) := by
  intro d hd t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [SimplexMap.pull_apply, formComponent]
  split
  · rename_i h
    rw [hu ⟨d.val, h⟩ hd _ (σ.mapsTo_ordered ht)]
    rfl
  · rfl

theorem pull_differential (hu : SmoothSliceAt U x) :
    Projected.EqOnSlice x (σ.pull (differential U)) (differential (σ.pull U)) := by
  intro d t ht
  have h := σ.pull_differential hu.freeze (Set.mem_univ (0 : ℝ)) d ht
  rw [changeParameter_differential, ← σ.changeParameter_pull, ← σ.changeParameter_pull,
    changeParameter_differential] at h
  exact h

end GlobalResolutions.Kernel.Bar.ScalarSlice
