module

public import Submersion.Higher
public import Submersion.Tor
public import Mathlib.Tactic.FinCases

/-!
# Ideal witnesses for smooth projections and submersions

The two-generator obstruction yields the existence conclusions of Theorem I
and Corollary 7.7 in the higher-dimensional paper. The four-entry presentation
here is redundant. The argument makes no closedness assertion about its ideal.
-/

@[expose] public section

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Submersion

/-- Present the same ideal by four explicit linear combinations. -/
theorem four_entries {R : Type} [CommRing R] (a : Fin 2 → R) :
    rowIdeal ![a 0, a 1, a 0 + a 1, a 0 - a 1] = rowIdeal a := by
  have h0 : a 0 ∈ rowIdeal a := (generator a 0).property
  have h1 : a 1 ∈ rowIdeal a := (generator a 1).property
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact (rowIdeal a).add_mem h0 h1
    · exact (rowIdeal a).sub_mem h0 h1
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem Obstruction.four_tor {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (h : Obstruction φ 2) : ∃ a : Fin 4 → A, Nontrivial (quotientTor φ (rowIdeal a)) := by
  obtain ⟨a, h⟩ := h.tor
  exact ⟨_, (four_entries a).symm ▸ h⟩

/-- Higher-dimensional Theorem I. The pullback has a four-entry ideal witness. -/
theorem euclidean_nonflatness {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r) :
    ¬ (projection (Coord m) (Coord r)).Flat ∧
    ∃ a : Fin 4 → Smooth (Coord m),
      Nontrivial (quotientTor (projection (Coord m) (Coord r)) (rowIdeal a)) := by
  have base : 2 ≤ m := by omega
  have h := (projection_obstruction (E := Coord m) (F := Coord r)
    (by simpa [Coord] using base) (by simpa [Coord] using hr)).1
  exact ⟨h.not_flat, h.four_tor⟩

namespace Mfld

/-- Corollary 7.7, including the planar extension from the interval paper. -/
theorem submersion_tor {E F X Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [T2Space Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    [Nonempty X] {p : X → Y} (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (base : 2 ≤ finrank ℝ F) (fiber : finrank ℝ F < finrank ℝ E) :
    (∃ a : Fin 4 → functions F Y, Nontrivial (quotientTor (pull hp.contMDiff) (rowIdeal a))) ∧
    ¬ (pull hp.contMDiff).Flat ∧ ∀ x, ¬ (stalkPull hp.contMDiff x).Flat :=
  ⟨(submersion_obstruction hp base fiber).1.four_tor, submersion_nonflat hp base fiber⟩

end Mfld
end Submersion
