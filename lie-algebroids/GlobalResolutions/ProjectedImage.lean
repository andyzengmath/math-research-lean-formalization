module

public import GlobalResolutions.GaugeInputs
public import GlobalResolutions.GaugeLeibniz

@[expose] public section

/-!
# Forms on the image of a projection
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Equality of every form component on the closed simplex at a parameter. -/
def EqOnSlice (x : E) (U V : Forms E R p) : Prop :=
  ∀ d t, t ∈ ordered p → U d (x, t) = V d (x, t)

/-- Each column of each component lies in the moving image. -/
def Fixed (x : E) (P U : Forms E R p) : Prop :=
  ∀ d t, t ∈ ordered p → ∀ v, P 0 (x, t) ![] * U d (x, t) v = U d (x, t) v

/-- A smooth projection acting on the left by a matrix of functions. -/
structure Projection (x : E) (P : Forms E R p) : Prop where
  smooth : SmoothSliceAt P x
  zero : ZeroFormAt P x
  idem : ∀ t ∈ ordered p, P 0 (x, t) ![] * P 0 (x, t) ![] = P 0 (x, t) ![]

variable {x : E} {P U V W : Forms E R p}

theorem EqOnSlice.symm (h : EqOnSlice x U V) : EqOnSlice x V U :=
  fun d t ht => (h d t ht).symm

theorem EqOnSlice.trans (h : EqOnSlice x U V) (k : EqOnSlice x V W) : EqOnSlice x U W :=
  fun d t ht => (h d t ht).trans (k d t ht)

/-- Relative differentiation respects agreement even at a face or corner. -/
theorem EqOnSlice.differential (h : EqOnSlice x U V) :
    EqOnSlice x (Bar.differential U) (Bar.differential V) := by
  intro d t ht
  cases d using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [differential_succ, differential_succ, exteriorDerivative, exteriorDerivative]
    exact extDerivWithin_congr' (fun s hs => h i.castSucc s hs) ht

theorem EqOnSlice.product {U' V' : Forms E R p}
    (h : EqOnSlice x U U') (g : EqOnSlice x V V') (m : ℤ) :
    EqOnSlice x (Bar.product m U V) (Bar.product m U' V') := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, h _ t ht, g _ t ht]

theorem Fixed.eq (h : Fixed x P U) (hz : ZeroFormAt P x) :
    EqOnSlice x (product 0 P U) U := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hz.product_left _ d ht, h d t ht]

theorem Projection.fixed (h : Projection x P) : Fixed x P P := by
  intro d t ht v
  by_cases hd : d = 0
  · subst d
    rw [Subsingleton.elim (α := Fin 0 → Times p) v ![], h.idem _ ht]
  · rw [h.zero d hd t ht]
    exact mul_zero _

theorem Projection.project (h : Projection x P) (U : Forms E R p) :
    Fixed x P (product 0 P U) := by
  intro d t ht v
  rw [h.zero.product_left _ d ht, ← mul_assoc, h.idem _ ht]

/-- The image is stable under right multiplication, for any total left degree. -/
theorem Fixed.product (h : Fixed x P U) (V : Forms E R p) (m : ℤ) :
    Fixed x P (Bar.product m U V) := by
  intro d t ht v
  simp only [product_eval, wedge_shuffle, Finset.mul_sum, mul_smul_comm]
  simp only [← mul_assoc, h _ _ ht]

end GlobalResolutions.Kernel.Bar.Projected
