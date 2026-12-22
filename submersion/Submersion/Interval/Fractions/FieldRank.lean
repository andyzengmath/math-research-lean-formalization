module

public import Submersion.Interval.Fractions.Field
public import Submersion.Interval.Fractions.Factors

/-!
# Generic rank and factorization over the real rational function field

A maximal minor over the field survives at some real point. Conversely
every real minor nonzero at a point gives a nonzero field minor. The same
representatives witness the algebraic identity and the derivative bounds.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a : ℝ} {D E b q r : ℕ} {M : ℝ → Mat b q} {A : RMat b q}

theorem field_columns (h : A.rank = r) :
    ∃ v : Fin r → Fin q, (A.submatrix id v).rank = r := by
  obtain ⟨ι, u, hu, span, li⟩ := exists_linearIndependent' FunctionField A.col
  let := Fintype.ofInjective u hu
  have card : Fintype.card ι = r := by
    rw [← finrank_span_eq_card li, span, A.finrank_span_range_col, h]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨u ∘ e, ?_⟩
  rw [← Matrix.finrank_span_range_col]
  exact (finrank_span_eq_card (li.comp e e.injective)).trans (Fintype.card_fin r)

theorem field_minor (A : RMat b q) :
    ∃ i : Index b q A.rank, (A.submatrix i.1 i.2).det ≠ 0 := by
  obtain ⟨v, hv⟩ := field_columns (A := A) rfl
  obtain ⟨u, hu⟩ := field_columns ((Matrix.rank_transpose _).trans hv)
  let B := A.submatrix u v
  have br : B.rank = Fintype.card (Fin A.rank) := by
    rw [Fintype.card_fin, ← B.rank_transpose]
    exact hu
  refine ⟨(u, v), ?_⟩
  exact (B.isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr br))).ne_zero

theorem minor_le {K : Type} [Field K] (N : Matrix (Fin b) (Fin q) K) (i : Index b q r)
    (ne : (N.submatrix i.1 i.2).det ≠ 0) : r ≤ N.rank := by
  have l := N.rank_submatrix_le i.1 i.2
  rwa [Matrix.rank_of_det_ne_zero ne, Fintype.card_fin] at l

theorem Presentation.minor_iff (h : Presentation a D M A) (ha : 0 < a)
    (i : Index b q r) :
    (A.submatrix i.1 i.2).det ≠ 0 ↔ ∃ t ∈ window a, minor (M t) i ≠ 0 := by
  have rep : Represents a (fun t ↦ minor (M t) i) (A.submatrix i.1 i.2).det := by
    simp only [minor, Matrix.det_apply', Matrix.of_apply, Matrix.submatrix_apply]
    apply Represents.sum
    intro σ
    apply (Represents.int _).mul
    exact Represents.prod Finset.univ fun j ↦ h.entry ha (i.1 (σ j)) (i.2 j)
  simpa [not_forall, and_assoc] using not_congr (rep.zero_iff ha)

theorem Presentation.rank (h : Presentation a D M A) (ha : 0 < a) :
    GenericRank a A.rank M := by
  have upper (t) (ht : t ∈ window a) : (Matrix.of (M t)).rank ≤ A.rank := by
    obtain ⟨i, ne⟩ := nonzero_minor (A := M t) rfl
    exact minor_le A i ((h.minor_iff ha i).mpr ⟨t, ht, ne⟩)
  obtain ⟨i, ne⟩ := field_minor A
  obtain ⟨t, ht, e⟩ := (h.minor_iff ha i).mp ne
  exact ⟨upper, t, ht, (upper t ht).antisymm (minor_le (Matrix.of (M t)) i e)⟩

theorem Presentation.product {C : ℝ → Mat b r} {L : ℝ → Mat r q} {P : RMat b r} {Q : RMat r q}
    (h : Presentation a D M A) (ha : 0 < a) (c : Presentation a E C P)
    (l : Presentation a E L Q) (e : ∀ t ∈ window a, M t = mix (C t) (L t)) :
    A = P * Q := by
  ext i j
  rw [Matrix.mul_apply]
  refine (h.entry ha i j).unique ha
    (Represents.sum Finset.univ (fun k ↦ (c.entry ha i k).mul (l.entry ha k j))) ?_
  intro t ht
  simp only [e t ht, mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The theorem with matrix rank and product taken in Frac(ℝ[X]). -/
theorem rational_interval (ha : 0 < a) (b q r D m : ℕ) :
    ∃ s E : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ (A : RMat b q) (M : ℝ → Mat b q), Presentation a D M A → A.rank = r →
      ∃ (P : RMat b r) (Q : RMat r q) (C : ℝ → Mat b r) (L : ℝ → Mat r q),
        Presentation a E C P ∧ Presentation a E L Q ∧ A = P * Q ∧
        (∀ t ∈ window a, M t = mix (C t) (L t) ∧ image (C t) = image (M t)) ∧
        fullNorm a m C + fullNorm a m L ≤ K * √(fullNorm a s M) := by
  obtain ⟨s, E, K, p, applyReal⟩ := rational_factors ha b q r D m
  refine ⟨s, E, K, p, fun A M h rk ↦ ?_⟩
  obtain ⟨C, L, c, l, eq, cost⟩ := applyReal M h.entries (rk ▸ h.rank ha)
  obtain ⟨P, u⟩ := c.present
  obtain ⟨Q, v⟩ := l.present
  exact ⟨P, Q, C, L, u, v, h.product ha u v (fun t ht ↦ (eq t ht).1), eq, cost⟩

end Submersion.Interval.Fractions
