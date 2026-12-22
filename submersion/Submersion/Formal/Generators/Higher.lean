module

public import Submersion.Formal.Generators.Detection

/-!
# Unbounded formal width in every base dimension at least three

Use the four powers from the nonflatness paper, centered at the
origin in a split three-space. The detected kernel has dimension
N with N arbitrarily large.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal.Generators

open PowerIdeal PowerIdeal.Graded Module

variable {d s : ℕ} (n : ℕ) (I : Space →L[ℝ] Coord d) (R : Coord d →L[ℝ] Space)

theorem column_lower (sec : ∀ x, R (I x) = x) {c : Fin s → Fin 4 → Base d}
    (h : Columns (modelRow n R) c) : order n ≤ s := by
  choose f hf using fun j i ↦ germ_surjective _ (c j i)
  let w (j) := detect n (down n I (f j (Fin.last 3)))
  have bound : finrank ℝ (Submodule.span ℝ (range w)) ≤ Fintype.card (Fin s) :=
    finrank_range_le_card w
  have le := (Submodule.finrank_mono (critical_span n I R h hf sec)).trans bound
  rw [kernel_dimension (show 2 ≤ order n from Nat.le_add_left 2 n), Fintype.card_fin] at le
  exact le

theorem count_lower (sec : ∀ x, R (I x) = x) : order n ≤ count (modelRow n R) := by
  obtain ⟨c,h⟩ := minimal_columns (modelRow n R)
  exact column_lower n I R sec h

/-- The number of formal columns is unbounded even at fixed row length four. -/
theorem unbounded (hd : 3 ≤ d) (N : ℕ) : ∃ a : Fin 4 → Base d, N < count a := by
  obtain ⟨i, r, sec⟩ := split_of_finrank_le (E := Space) (F := Coord d)
    (by simpa [Space, Coord] using hd)
  exact ⟨modelRow N r, lt_of_lt_of_le (show N < order N from Nat.lt_add_of_pos_right
    (by decide : 0 < 2)) (count_lower N i r sec)⟩

end Submersion.Formal.Generators
