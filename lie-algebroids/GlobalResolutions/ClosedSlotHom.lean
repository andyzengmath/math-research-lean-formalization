module

public import GlobalResolutions.BarInputCochain
public import GlobalResolutions.BarZeroFormFaces
public import GlobalResolutions.BarChangeReading

@[expose] public section

/-!
# The source Hom sum at a closed zero-form
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

/-- Closedness in the source Hom complex, tested only on the closed simplex over x. -/
def HomClosedAt (m : Fin k → ℤ) (f : Input k → Forms E A p) (i : Fin k) (x : E) : Prop :=
  ∀ d t, t ∈ ordered p →
    homDifferential (m i) (f (.inl i.succ)) (f (.inr i)) (f (.inl i.castSucc)) d (x, t) = 0

/-- A morphism vanishing on the simplex also vanishes on each restricted word. -/
theorem faceSeries_zero_input (m : Fin k → ℤ) {f : Input k → Forms E A p} (i : Fin k)
    (h : ∀ d t, t ∈ ordered p → f (.inr i) d (x, t) = 0) : faceSeries m f x = 0 := by
  refine Face.ext_normalized (faceSeries_normalized _ _ _) Raw.Cochain.Normalized.zero ?_
  intro q e
  rw [faceSeries_apply, Raw.Cochain.zero_val]
  refine series_zero_input _ i ?_
  intro d t ht
  ext v
  rw [e.pull_apply, h _ _ (e.mapsTo_ordered ht)]
  rfl

/-- At the marked slot use closedness. Differentiating a different morphism
retains the zero-form in a Taylor word of arity at least two. -/
theorem homCochain_zeroForm {m : Fin (k + 1) → ℤ} {f : Input (k + 1) → Forms E A p}
    (i : Fin (k + 1)) (hz : ZeroFormAt (f (.inr i)) x) (hc : HomClosedAt m f i x) :
    homCochain m f x = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Change.dMap_degrees, Change.dMap_replace]
  apply smul_eq_zero_of_right
  by_cases ha : i = a
  · subst a
    apply faceSeries_zero_input (k := k + 1) _ i
    rw [Function.update_self]
    exact hc
  · refine faceSeries_zeroForm_higher (k := k + 1) _ i ?_ ?_
    · rw [Function.update_of_ne (by simpa using ha)]
      exact hz
    · omega

end GlobalResolutions.Kernel.Bar
