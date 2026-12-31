module

public import GlobalResolutions.ProjectedImage
public import GlobalResolutions.BarMarkedSlice
public import GlobalResolutions.BarObjectCochain

@[expose] public section

/-!
# Cochains from representatives on a closed simplex

Every face maps its closed domain into the original simplex. The series
therefore depend only on the given representatives over one parameter.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p k : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {x : E}

theorem faceSeries_congr {m : Fin k → ℤ} {f g : Input k → Forms E R p}
    (h : ∀ i, EqOnSlice x (f i) (g i)) : faceSeries m f x = faceSeries m g x := by
  unfold faceSeries
  congr 1
  funext q e
  apply series_congr
  intro i d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [e.pull_apply, e.pull_apply, h i _ _ (e.mapsTo_ordered ht)]

/-- Agreement at a single object suffices, including its edge identity. -/
theorem objectCochain_congr {l : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {path : Fin (k + 1) → Fin (l + 1)}
    {f g : Input k → Forms E (Matrix n n ℝ) p} {a : Fin (k + 1)}
    (h : EqOnSlice x (f (.inl a)) (g (.inl a))) :
    objectCochain obj path f x a = objectCochain obj path g x a := by
  unfold objectCochain objectFaceSeries
  congr 1
  exact faceSeries_congr (fun _ => h)

theorem replace_congr {b : ℕ} {c : Change k b} {f : Input k → Forms E R p}
    {U V : Forms E R p} (he : EqOnSlice x U V) (i : Input c.arity) :
    EqOnSlice x (c.replace f U i) (c.replace f V i) := by
  unfold Change.replace Pattern.replace
  cases origin c.1.total c.2 i with
  | none => exact he
  | some => exact fun _ _ _ => rfl

end GlobalResolutions.Kernel.Bar.Projected
