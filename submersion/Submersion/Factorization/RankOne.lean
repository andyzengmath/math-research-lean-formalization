module

public import Submersion.Factorization.Tails

/-!
# First-order splitting on a punctured tail

We present matrices entrywise. At a point, rank one means nonzero and
representable as an outer product. The two vectors witnessing pointwise rank
do not come with any regularity or compatibility as the point varies.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization

variable {p q : ℕ} {δ : ℝ}

/-- The input of Theorem II, with the zero extension included. -/
structure RankOneCurve (δ : ℝ) (F : Fin p → Fin q → ℝ → ℝ) : Prop where
  pos : 0 < δ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (F i j) (Ioo (-δ) δ)
  zero : ∀ i j x, x ≤ 0 → F i j x = 0
  flat : ∀ i j, FlatAt (F i j) 0
  nonzero : ∀ x ∈ Ioo 0 δ, ∃ i j, F i j x ≠ 0
  outer : ∀ x ∈ Ioo 0 δ, ∃ a : Fin p → ℝ, ∃ b : Fin q → ℝ, ∀ i j, F i j x = a i * b j

/-- The pair of vector functions and the tail are chosen before the decay powers. -/
def Split (P : ℝ → (ℝ → ℝ) → Prop) (δ : ℝ) (F : Fin p → Fin q → ℝ → ℝ) : Prop :=
  ∃ ε ∈ Ioc 0 δ, ∃ a : Fin p → ℝ → ℝ, ∃ b : Fin q → ℝ → ℝ,
    (∀ i, P ε (a i)) ∧ (∀ j, P ε (b j)) ∧
    ∀ x ∈ Ioo 0 ε, ∀ i j, F i j x = a i x * b j x

/-- The bounded lifting proposition of §3, requiring only eventual bounds. -/
def BoundedLifts (p q : ℕ) : Prop :=
  ∀ δ (F : Fin p → Fin q → ℝ → ℝ), RankOneCurve δ F → Split BoundedFactor δ F

/-- Theorem II in fixed dimensions. -/
def RapidSplitting (p q : ℕ) : Prop :=
  ∀ δ (F : Fin p → Fin q → ℝ → ℝ), RankOneCurve δ F → Split RapidFactor δ F

/-- The common divisor handles both powers at once and preserves pointwise rank. -/
theorem RankOneCurve.divide [NeZero p] [NeZero q] {F : Fin p → Fin q → ℝ → ℝ}
    (h : RankOneCurve δ F) :
    ∃ r : ℝ → ℝ, ∃ G : Fin p → Fin q → ℝ → ℝ,
      ContDiff ℝ ∞ r ∧ FlatAt r 0 ∧ RankOneCurve δ G ∧
        ∀ x ∈ Ioo 0 δ, ∀ i j, F i j x = r x ^ 2 * G i j x := by
  obtain ⟨r, sr, fr, positive, div⟩ := flat_division (f := fun z : Fin p × Fin q ↦ F z.1 z.2)
    isOpen_Ioo (show 0 ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr h.pos, h.pos⟩)
    (fun _ ↦ h.smooth _ _) (fun _ ↦ h.flat _ _)
  let G (i : Fin p) (j : Fin q) (x : ℝ) := F i j x / r x ^ 2
  have eq (x) (hx : x ∈ Ioo 0 δ) (i j) : F i j x = r x ^ 2 * G i j x :=
    (mul_div_cancel₀ _ (pow_ne_zero _ (positive x hx.1.ne').ne')).symm
  refine ⟨r, G, sr, fr, ⟨h.pos, fun i j ↦ (div (i,j) 2).1, ?_,
    fun i j ↦ (div (i,j) 2).2, ?_, ?_⟩, eq⟩
  · intro i j x hx
    simp [G, h.zero i j x hx]
  · intro x hx
    obtain ⟨i, j, hn⟩ := h.nonzero x hx
    exact ⟨i, j, div_ne_zero hn (pow_ne_zero _ (positive x hx.1.ne').ne')⟩
  · intro x hx
    obtain ⟨a, b, hab⟩ := h.outer x hx
    refine ⟨a, fun j ↦ b j / r x ^ 2, fun i j ↦ ?_⟩
    unfold G
    rw [hab i j, mul_div_assoc]

theorem rapid_of_bounded [NeZero p] [NeZero q] (lift : BoundedLifts p q) :
    RapidSplitting p q := by
  intro δ F h
  obtain ⟨r, G, sr, fr, g, eq⟩ := h.divide
  obtain ⟨ε, he, a, b, ha, hb, ab⟩ := lift δ G g
  refine ⟨ε, he, fun i ↦ scaled r (a i), fun j ↦ scaled r (b j),
    fun i ↦ scaled_factor he.1 sr fr (ha i), fun j ↦ scaled_factor he.1 sr fr (hb j), ?_⟩
  intro x hx i j
  rw [eq x ⟨hx.1, hx.2.trans_le he.2⟩, ab x hx]
  simp only [scaled, ite_eq_left hx.1]
  ring

/-- One row requires only a constant left factor in the bounded problem. -/
theorem rapid_row [NeZero q] : RapidSplitting 1 q := by
  apply rapid_of_bounded
  intro δ G g
  refine ⟨δ, ⟨g.pos, le_rfl⟩, fun _ _ ↦ 1, G 0,
    fun _ ↦ bounded_of_smooth g.pos contDiffOn_const,
    fun j ↦ bounded_of_smooth g.pos (g.smooth _ _), ?_⟩
  intro x _ i j
  rw [Subsingleton.elim i 0, one_mul]

theorem rapid_column [NeZero p] : RapidSplitting p 1 := by
  apply rapid_of_bounded
  intro δ G g
  refine ⟨δ, ⟨g.pos, le_rfl⟩, fun i ↦ G i 0, fun _ _ ↦ 1,
    fun i ↦ bounded_of_smooth g.pos (g.smooth _ _),
    fun _ ↦ bounded_of_smooth g.pos contDiffOn_const, ?_⟩
  intro x _ i j
  rw [Subsingleton.elim j 0, mul_one]

end Submersion.Factorization
