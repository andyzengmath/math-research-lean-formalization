module

public import GlobalResolutions.ScalarEdgeBoundary
public import GlobalResolutions.ScalarEdgeCups

@[expose] public section

/-!
# The scalar bar equation on the edge

Both sides reduce to the same two ordered endpoint products.
For a single function they give the usual endpoint difference.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem component_unary {p : ℕ} {q : Fin 1 → ℕ}
    (f : ∀ i, Bar.Form E A p (q i)) (x : E) :
    component f x = component (q := fun _ : Fin 1 => q 0) (fun _ => f 0) x := by
  obtain ⟨k, rfl⟩ : ∃ k, q = fun _ => k := ⟨q 0, funext fun i => by rw [Fin.eq_zero i]⟩
  congr 1
  funext i
  rw [Fin.eq_zero i]

variable [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

theorem edge_equation {n : ℕ} {q : Fin (n + 1) → ℕ} {f : ∀ i, Bar.Form E A 1 (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) :
    omissions f x + (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • orderedCup f x i) =
      (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • component (derived f i) x) +
        ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • component (merged f i) x := by
  simp only [derived_succ, merged_succ, component_succ]
  exact (edge_target f x).trans (Edge.source hf hx).symm

/-- The component of a single relative differential is the endpoint difference. -/
theorem function_edge {g : Bar.Form E A 1 0} (hg : Bar.SmoothForm P g) (hx : x ∈ P) :
    component (q := fun _ : Fin 1 => 1) (fun _ => Bar.exteriorDerivative g) x =
      g (x, Bar.vertex 1) ![] - g (x, Bar.vertex 0) ![] := by
  have h := edge_equation (f := fun _ : Fin 1 => g) (fun _ => hg) hx
  have hp : suspendedPrefix (fun _ : Fin 1 => 0) 0 = 0 := by decide
  rw [edge_omissions_single, Endpoint.vertexValue_zeroForm, Endpoint.vertexValue_zeroForm,
    Fintype.sum_empty, add_zero, Fin.sum_univ_one, hp, zpow_zero, one_smul, Fintype.sum_empty,
    add_zero, component_unary] at h
  exact h.symm

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
