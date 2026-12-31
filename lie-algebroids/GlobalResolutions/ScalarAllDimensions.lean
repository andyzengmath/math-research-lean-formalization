module

public import GlobalResolutions.ScalarVertexEquation
public import GlobalResolutions.ScalarEdgeEquation
public import GlobalResolutions.ScalarDimensionSupport

@[expose] public section

/-!
# The scalar bar equation in every dimension

The cochain and the proper cuts use the same definitions on vertices,
edges and higher simplices. Each side vanishes term by term outside
the degree prescribed by the sum of the suspended degrees.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {n p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Bar.Form E A p (q i)}

/-- The suspended scalar bar equation in every simplex dimension.
At p = 0 the omission term vanishes. At p = 1 it can contribute only for a unary word. -/
theorem bar_equation (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) :
    omissions f x + (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • orderedCup f x i) =
      (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • component (derived f i) x) +
        ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • component (merged f i) x := by
  match p with
  | 0 => exact vertex_equation f x
  | 1 => exact edge_equation hf hx
  | m + 2 =>
    simp only [derived_succ, merged_succ]
    exact scalar_bar_equation hf hx

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
