module

public import GlobalResolutions.BarDegenerateProduct
public import GlobalResolutions.BarSeries
public import GlobalResolutions.TwistObject

@[expose] public section

/-!
# Degenerate values of the insertion series

The expansion vanishes before grouping form degrees or insertion
counts. The complete object series retains the identity on edges.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.SimplexMap

variable {p d k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (σ : SimplexMap p (d + 1)) (hσ : ¬ StrictMono σ)
include hσ

section Insertions

variable (m : Fin k → ℤ) (f : Input k → Forms E A p)

theorem expanded_pull_zero (z : ExpansionIndex (d + 1) k) (x : E) :
    expanded m (fun i => σ.pull (f i)) z x = 0 := by
  rw [expanded_succ, contribution]
  split
  · rename_i hN
    exact σ.rawTerm_pull_zero hσ hN f _ _ _ _ x
  · rfl

theorem hasSum_expanded_pull_zero (x : E) :
    HasSum (fun z => expanded m (fun i => σ.pull (f i)) z x) 0 := by
  simp_rw [σ.expanded_pull_zero hσ m f]
  exact hasSum_zero

theorem word_pull_zero (j : Counts k) (x : E) :
    word m (fun i => σ.pull (f i)) j x = 0 :=
  σ.fullWord_pull_zero hσ f (input j) (slotDegree j m) (chi j m) x

theorem hasSum_word_pull_zero (x : E) :
    HasSum (fun j => word m (fun i => σ.pull (f i)) j x) 0 := by
  simp_rw [σ.word_pull_zero hσ m f]
  exact hasSum_zero

theorem series_pull_zero (x : E) : series m (fun i => σ.pull (f i)) x = 0 :=
  (σ.hasSum_word_pull_zero hσ m f x).tsum_eq

theorem taylor_pull_zero (x : E) : taylor m (fun i => σ.pull (f i)) x = 0 :=
  σ.series_pull_zero hσ m f x

end Insertions

variable (m : Fin 0 → ℤ) (f : Input 0 → Forms E A p) (x : E)

/-- In the full object series only length zero can contribute. -/
theorem hasSum_objectTerm_pull :
    HasSum (fun n => objectTerm m (fun i => σ.pull (f i)) n x) (if d = 0 then 1 else 0) := by
  have he (n : ℕ) : objectTerm m (fun i => σ.pull (f i)) n x =
      if n = 0 then (if d = 0 then 1 else 0) else 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      exact σ.word_pull_zero hσ m f (fun _ => n + 1) x
  simp_rw [he]
  exact hasSum_ite_eq _ _

theorem objectValue_pull :
    objectValue m (fun i => σ.pull (f i)) x = if d = 0 then 1 else 0 := by
  have h := σ.hasSum_objectTerm_pull hσ m f x
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  rfl

end GlobalResolutions.Kernel.Bar.SimplexMap
