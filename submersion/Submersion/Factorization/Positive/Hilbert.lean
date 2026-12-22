module

public import Submersion.Factorization.Positive.Columns
public import Submersion.Factorization.Positive.HilbertSchmidt
public import Submersion.Factorization.Positive.Outer
public import Submersion.Factorization.Positive.Splitting

/-!
# Theorem III in Hilbert–Schmidt spaces

The input norm is the square sum on any chosen Hilbert basis. For the output
the basis of the Euclidean plane gives exactly the Hilbert sum of two columns.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Asymptotics
open scoped ContDiff

namespace Submersion.Factorization.Positive

open Module
open scoped InnerProductSpace

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {I : Set ℝ}

/-- Positive rank-one Hilbert curves, with the same two columns and all
three decay estimates on the original interval. -/
theorem hilbert_schmidt (b : HilbertBasis ι ℝ H) (G : ℝ → HS ι H)
    (interval : I.OrdConnected) (op : IsOpen I) (mem : 0 ∈ I)
    (symm : ∀ t ∈ I, ∀ x y, ⟪HS.operator b (G t) x, y⟫_ℝ = ⟪x, HS.operator b (G t) y⟫_ℝ)
    (pos : ∀ t ∈ I, ∀ x, 0 ≤ ⟪HS.operator b (G t) x, x⟫_ℝ)
    (regular : ContDiffOn ℝ 6 G I) (smooth : ContDiffOn ℝ ∞ G (I \ {0}))
    (rank : ∀ t ∈ I \ {0},
      finrank ℝ (LinearMap.range (HS.operator b (G t)).toLinearMap) = 1)
    (small : ∀ n : ℕ, G =O[𝓝 (0:ℝ)] (fun x ↦ x^n)) :
    ∃ C : ℝ → WithLp 2 (H × H),
      ContDiffOn ℝ 2 C I ∧ ContDiffOn ℝ ∞ C (I \ {0}) ∧
      (∀ t ∈ I, HS.operator b (G t) =
        columns (C t) ∘L ContinuousLinearMap.adjoint (columns (C t))) ∧
      ∀ j ≤ 2, ∀ n : ℕ, iteratedDeriv j C =O[𝓝 (0:ℝ)] (fun x ↦ x^n) := by
  have curve := PositiveCurve.of_inclusion (HS.operator b) interval op mem
    regular smooth (rapid_iff.mpr small) (fun t ht ↦
      outer _ (symm t ht.1) (pos t ht.1) (rank t ht))
  obtain ⟨a, d, ha, hd, e⟩ := positive_splitting I _ curve
  let C := fun t ↦ WithLp.toLp 2 (a t, d t)
  have jets : SecondJet I C := pair_jet op mem ha hd
  refine ⟨C, jets.regular, jets.smooth, ?_, ?_⟩
  · intro t ht
    apply ContinuousLinearMap.ext
    intro x
    rw [columns_gram]
    exact e t ht x
  · intro j hj
    apply rapid_iff.mp
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
    · simpa using jets.value
    · simpa using jets.velocity
    · simpa [iteratedDeriv_succ] using jets.acceleration

end Submersion.Factorization.Positive
