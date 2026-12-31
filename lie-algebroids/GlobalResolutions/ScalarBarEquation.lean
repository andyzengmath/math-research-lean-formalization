module

public import GlobalResolutions.ScalarEndpointCup
public import GlobalResolutions.EndpointFunction

@[expose] public section

/-!
# The scalar bar equation on simplices of dimension at least two

All ordinary degrees are allowed. The two time endpoints contribute
the products with a vertex factor. Each nonzero proper cut uses
the shared vertex determined by the suspended prefix degree.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

theorem sourceBarSum_eq_full_add_vertex_cups :
    sourceBarSum f x = fullDifferential f x +
      ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • Endpoint.cup f x i := by
  rw [Endpoint.source_with_vertices hf hx, Endpoint.sum_cup]
  simp only [sub_eq_add_neg, add_assoc]

/-- A sum over all simplex splits for each proper time cut. -/
theorem sourceBarSum_eq_full_add_splits :
    sourceBarSum f x = fullDifferential f x + ∑ i : Fin n,
      (-1 : ℝ) ^ suspendedPrefix q i.succ • ∑ v, Scalar.cutAt f x i v := by
  simp only [sourceBarSum_eq_full_add_vertex_cups hf hx, ← Scalar.orderedCup_sum,
    Scalar.orderedCup_eq_cup]

/-- Section 9 with the vertex convention for a function and one term per proper cut.
When n = 0 the two sums over adjacent positions are empty. -/
theorem scalar_bar_equation :
    (∑ v : Fin (m + 3), (-1 : ℝ) ^ v.val •
        Scalar.component (fun i => (Bar.Face.omitVertex v).pullForm (f i)) x) +
      (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • Scalar.orderedCup f x i) =
    (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • Scalar.component (differentiated f i) x) +
      ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • Scalar.component (mergedWord f i) x := by
  simp only [Scalar.component_succ, Scalar.orderedCup_eq_cup]
  rw [← sourceBarSum_words, sourceBarSum_eq_full_add_vertex_cups hf hx]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
