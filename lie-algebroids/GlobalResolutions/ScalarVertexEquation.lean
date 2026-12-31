module

public import GlobalResolutions.ScalarOperations

@[expose] public section

/-!
# The scalar bar equation at a vertex

A nonzero vertex factor requires a single function. Only a binary word can
contribute to either the cut or the merger sum. In that case both
terms evaluate the same ordered product with the same prefix sign.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem wedge_vertex {a b : ℕ} (g : Bar.Form E A 0 a) (h : Bar.Form E A 0 b) (x : E) :
    Bar.wedge g h (x, 0) 0 = g (x, 0) 0 * h (x, 0) 0 := by
  cases b with
  | zero => exact Bar.wedge_zero_right g h _ _
  | succ b =>
    rw [ContinuousAlternatingMap.map_coord_zero (Bar.wedge g h (x, 0)) (0 : Fin (a + b + 1)) rfl,
      ContinuousAlternatingMap.map_coord_zero (h (x, 0)) 0 rfl, mul_zero]

section

variable {q : Fin 2 → ℕ} (f : ∀ i, Bar.Form E A 0 (q i)) (x : E)

theorem orderedCup_vertex_binary :
    orderedCup f x 0 = f 0 (x, 0) 0 * f 1 (x, 0) 0 := by
  rw [orderedCup_sum, Fin.sum_univ_one, cutAt, splitProduct,
    component_single, component_single, whole_pull, whole_pull]
  rfl

theorem component_merged_vertex_binary :
    component (merged f 0) x = f 0 (x, 0) 0 * f 1 (x, 0) 0 := by
  rw [component_single]
  exact wedge_vertex (f 0) (f 1) x

end

variable {n : ℕ} {q : Fin (n + 1) → ℕ} (f : ∀ i, Bar.Form E A 0 (q i)) (x : E)

theorem component_derived_vertex (i : Fin (n + 1)) :
    component (derived f i) x = 0 := by
  cases n with
  | zero =>
    rw [Fin.eq_zero i, component_single]
    exact ContinuousAlternatingMap.map_coord_zero _ ⟨0, by simp⟩ rfl
  | succ n => exact component_vertex_zero _ _ (by omega)

theorem orderedCup_vertex_zero (i : Fin n) (h : n ≠ 1) : orderedCup f x i = 0 := by
  rw [orderedCup_sum, Fin.sum_univ_one, cutAt, splitProduct]
  have hs : i.succ.castSucc.val ≠ 1 ∨ n + 1 - i.succ.castSucc.val ≠ 1 := by omega
  rcases hs with hl | hr
  · rw [component_vertex_zero _ x hl, zero_mul]
  · rw [component_vertex_zero _ x hr, mul_zero]

theorem orderedCup_eq_merged_vertex (i : Fin n) :
    orderedCup f x i = component (merged f i) x := by
  by_cases h : n = 1
  · subst n
    rw [Fin.eq_zero i, orderedCup_vertex_binary, component_merged_vertex_binary]
  · rw [orderedCup_vertex_zero f x i h, component_vertex_zero _ _ h]

theorem vertex_equation :
    omissions f x + (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • orderedCup f x i) =
      (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • component (derived f i) x) +
        ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • component (merged f i) x := by
  simp only [component_derived_vertex, smul_zero, Finset.sum_const_zero,
    orderedCup_eq_merged_vertex]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
