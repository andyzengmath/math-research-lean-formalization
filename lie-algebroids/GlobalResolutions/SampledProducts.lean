module

public import GlobalResolutions.FactorCharts
public import GlobalResolutions.ProductFamily

@[expose] public section

/-!
# Finite coefficient families sampled along a kernel word

A letter selects a jointly smooth coefficient from a fixed finite family.
Every time slot uses one auxiliary argument independent of the external
parameter. The linear output maps, including signs, also range over a
fixed finite family. Compactness now supplies all growth constants.
-/

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

open NormalSeries

variable {I J B L E V A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} {P : Set V} {W : Set (E × V)}
    {p k d : ℕ} {formDegree : L → ℕ}

/-- All slots sample the same compact auxiliary set P, at every length N. -/
structure Samples (P : Set V) (r : ℕ) where
  atSlot : ∀ {N : ℕ}, Fin N → Times N × Times r → V
  measurable : ∀ {N} (i : Fin N), AEStronglyMeasurable (atSlot i) (measure N r)
  mem : ∀ {N} (i : Fin N), ∀ᵐ t ∂measure N r, atSlot i t ∈ P

/-- A summand indexed by j uses one coefficient at each slot of the word.
The output label can encode its sign, its matrix component or a vanishing term. -/
structure Expansion (I J B L : Type*) (formDegree : L → ℕ) (p k d : ℕ) where
  words : ∀ n, Finset (WordCount.Word L formDegree p k d n)
  letter : ∀ n (w : WordCount.Word L formDegree p k d n), J → Fin (n + w.higher + k) → I
  component : ∀ n, WordCount.Word L formDegree p k d n → J → B

namespace Expansion

variable [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Expansion I J B L formDegree p k d) (z : Samples P (p - 1))
    (f : I → E × V → A) (π : B → A →L[ℝ] F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W) (hin : U ×ˢ P ⊆ W)

/-- Evaluate every slot in the given order at its own time and the shared cube. -/
def products : ProductFamily U (fun _ => A) F J L formDegree p k d where
  words := S.words
  term n w :=
    { output := fun j => π (S.component n w j)
      slot := fun j i x t => f (S.letter n w j i) (x, z.atSlot i t)
      smooth := fun j i => (z.mem i).mono fun _ ht =>
        factor_smooth hf hin (S.letter n w j i) ht
      measurable := fun j i _ hx =>
        factor_measurable hf hin (S.letter n w j i) hx (z.measurable i) (z.mem i) }

theorem slotBounds [Finite I] (hW : IsOpen W) (hP : IsCompact P) :
    (S.products z f π hf hin).SlotBounds := by
  intro K hKU hK m
  obtain ⟨R, hR, bound⟩ := factor_bounds hW hf hin hP hKU hK m
  refine ⟨R, hR, ?_⟩
  intro n w _ j i
  filter_upwards [z.mem i] with t ht
  exact fun x hx => bound (S.letter n w j i) x hx _ ht

variable [Fintype J] [Finite B]

theorem outputBounds : (S.products z f π hf hin).OutputBounds := by
  obtain ⟨C, hC⟩ := (finite_range (fun b => ‖π b‖)).bddAbove
  refine ⟨Fintype.card J * (max 0 C * ‖(1 : A)‖), by positivity, ?_⟩
  intro n w _
  calc
    _ ≤ ∑ _j : J, max 0 C * ‖(1 : A)‖ := by
      apply Finset.sum_le_sum
      intro j _
      have h := hC (mem_range_self (S.component n w j))
      exact mul_le_mul_of_nonneg_right (h.trans (le_max_right _ _)) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [Finite I] [FiniteDimensional ℝ E] [CompleteSpace F]

/-- All constants are derived from the finite families and the compact range.
No input is indexed by the order of differentiation. -/
theorem controlled (hW : IsOpen W) (hP : IsCompact P) (hU : IsOpen U) :
    ((S.products z f π hf hin).family hU).Controlled :=
  (S.products z f π hf hin).controlled hU (S.outputBounds z f π hf hin)
    (S.slotBounds z f π hf hin hW hP)

end Expansion

end GlobalResolutions.Kernel
