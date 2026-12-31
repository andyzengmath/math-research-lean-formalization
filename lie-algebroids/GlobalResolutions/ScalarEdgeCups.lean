module

public import GlobalResolutions.ScalarOperations

@[expose] public section

/-!
# The scalar target on an edge

For a single letter the omissions give the terminal value minus
the initial value. Longer words vanish on vertices, leaving exactly
the two ordered products from the proper cuts.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

open Endpoint

variable {n : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem edge_omissions_single {q : Fin 1 → ℕ}
    (f : ∀ i, Coefficient E A 0 (q i)) (x : E) :
    omissions f x = vertexValue (f 0) x 1 - vertexValue (f 0) x 0 := by
  change (∑ v : Fin 2, (-1 : ℝ) ^ v.val •
    component (fun i => (Bar.Face.omitVertex v).pullForm (f i)) x) = _
  rw [Fin.sum_univ_two, component_single, component_single, vertex_pull, vertex_pull]
  simp [sub_eq_add_neg]

variable {q : Fin (n + 2) → ℕ} (f : ∀ i, Coefficient E A 0 (q i)) (x : E)

private theorem edge_cup (i : Fin (n + 1)) :
    orderedCup f x i = (if i = 0 then firstProduct f x else 0) +
      (if i = Fin.last n then lastProduct f x else 0) := by
  rw [orderedCup_sum, Fin.sum_univ_two, show (1 : Fin 2) = Fin.last (0 + 1) from rfl,
    cutAt_first, cutAt_last]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last, Nat.add_right_cancel_iff]

/-- For a binary word the two endpoint tests occur at the same proper cut. -/
theorem edge_cups :
    (∑ i : Fin (n + 1), (-1 : ℝ) ^ suspendedPrefix q i.succ • orderedCup f x i) =
      -firstProduct f x + (-1 : ℝ) ^ suspendedPrefix q (Fin.last (n + 1)) • lastProduct f x := by
  have hs : (-1 : ℝ) ^ suspendedPrefix q (0 : Fin (n + 1)).succ • firstProduct f x =
      -firstProduct f x := by
    by_cases h : firstProduct f x = 0
    · simp [h]
    have hc : cutAt f x 0 0 ≠ 0 := by simpa [cutAt_first] using h
    have he : suspendedPrefix q (0 : Fin (n + 1)).succ = -1 :=
      eq_neg_of_add_eq_zero_right (cutAt_support f x hc).1
    rw [he, zpow_neg_one, inv_neg, inv_one, neg_one_smul]
  simp only [edge_cup, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs, Fin.succ_last]

/-- All edge contributions with the vertex value on its original side. -/
theorem edge_target [CompleteSpace A] {q : Fin (n + 1) → ℕ}
    (f : ∀ i, Coefficient E A 0 (q i)) (x : E) :
    omissions f x + (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • orderedCup f x i) =
      -firstProduct f x + (-1 : ℝ) ^ suspendedPrefix q (Fin.last n) • lastProduct f x := by
  cases n with
  | zero =>
    have hp : suspendedPrefix q (Fin.last 0) = 0 := by
      simp [suspendedPrefix, ← Finset.filter_gt_eq_Iio]
    rw [Fintype.sum_empty, add_zero, edge_omissions_single, firstProduct, lastProduct,
      wordIntegral_empty, wordIntegral_empty, mul_one, one_mul, hp, zpow_zero, one_smul,
      sub_eq_add_neg, add_comm]
    rfl
  | succ n =>
    have hz : omissions f x = 0 := by
      simp [omissions, component_vertex_zero _ _ (show n + 2 ≠ 1 by omega)]
    rw [hz, zero_add, edge_cups]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
