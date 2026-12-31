module

public import GlobalResolutions.CutFaceProduct

@[expose] public section

/-!
# The signed scalar cochain in a specified simplex dimension

Use the signed word integral in positive dimension. At a vertex
only a single function can contribute. The surplus determines
the unique possible dimension of a nonzero value.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {N p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ}

/-- Evaluation at a fixed external parameter on the indicated simplex. -/
def component (f : ∀ i, Bar.Form E A p (q i)) (x : E) : A := by
  cases p with
  | zero => exact if h : N = 1 then f ⟨0, by omega⟩ (x, 0) 0 else 0
  | succ d => exact wordIntegral f x

theorem component_succ (f : ∀ i, Bar.Form E A (p + 1) (q i)) (x : E) :
    component f x = wordIntegral f x := rfl

theorem component_single {q : Fin 1 → ℕ} (f : ∀ i, Bar.Form E A 0 (q i)) (x : E) :
    component f x = f 0 (x, 0) 0 := rfl

theorem component_vertex_zero (f : ∀ i, Bar.Form E A 0 (q i)) (x : E) (h : N ≠ 1) :
    component f x = 0 := by
  simp [component, h]

theorem component_degree {f : ∀ i, Bar.Form E A p (q i)} {x : E}
    (h : component f x ≠ 0) : 1 + Cut.surplus q = (p : ℤ) := by
  cases p with
  | zero =>
    by_cases hN : N = 1
    · subst N
      have hz : q 0 = 0 := by
        by_contra hq
        apply h
        rw [component_single]
        exact ContinuousAlternatingMap.map_coord_zero _ ⟨0, Nat.pos_of_ne_zero hq⟩ rfl
      simp [Cut.surplus, hz]
    · exact (h (component_vertex_zero f x hN)).elim
  | succ d =>
    rw [component_succ] at h
    rw [wordIntegral_degree h]
    omega

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
