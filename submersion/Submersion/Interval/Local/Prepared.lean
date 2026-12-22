module

public import Submersion.Interval.Local.Leading

/-!
# The scalar preparation and block problems

Only a selected scalar entry needs a preparation. All Hilbert-valued
data may still vary with the input. A block answer supplies factors for
the last input columns, with each new column in the full block image,
including at the roots of the scalar divisor.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

/-- A real monic polynomial with the displayed real factorization.
For quadratics we only bound the real and imaginary parts separately. -/
inductive Split (a : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | one : Split a 0 (fun _ ↦ 1)
  | linear {k h} (z : ℝ) (hz : z ∈ box a) (rest : Split a k h) :
      Split a (k+1) (fun x ↦ (x-z) * h x)
  | quadratic {k h} (z b : ℝ) (hz : z ∈ box a) (hb : b ∈ Ioo (0:ℝ) a)
      (rest : Split a k h) : Split a (k+2) (fun x ↦ ((x-z)^2 + b^2) * h x)

theorem Split.near {a : ℝ} {k : ℕ} {h : ℝ → ℝ} (p : Split a k h) (x : ℝ) :
    ∀ᶠ t in 𝓝[≠] x, h t ≠ 0 := by
  induction p with
  | one => exact Eventually.of_forall fun _ ↦ one_ne_zero
  | linear z _ _ ih =>
    have ne : ∀ᶠ t in 𝓝[≠] x, t ≠ z := by
      by_cases hz : z = x
      · subst z
        exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin (Ne.symm hz)
    filter_upwards [ne, ih] with t ht h
    exact mul_ne_zero (sub_ne_zero.mpr ht) h
  | quadratic z b _ hb _ ih =>
    filter_upwards [ih] with t ht
    exact mul_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb.1)).ne' ht

/-- Multiplication by u makes the detected scalar entry monic. -/
structure Prepared (g : ℝ → ℝ) (a : ℝ) (k s : ℕ) (B : ℝ) (h u v : ℝ → ℝ) : Prop where
  split : Split a k h
  unit : Bound (box (4*a)) s u B
  inverse : Bound (box (4*a)) s v B
  toMonic : ∀ t ∈ box (4*a), h t = u t * g t
  cancel : ∀ t ∈ box (4*a), v t * u t = 1

/-- Sequential form of the scalar preparation input. Only the scalar
functions need a common box. Late indices can depend on the requested order. -/
def ScalarPreparation : Prop :=
  ∀ (D : ℕ) (c : ℝ), 0 < c → ∀ g : ℕ → ℝ → ℝ,
    (∀ l, Bound (box 1) l (g l) 1) →
    (∀ l, ∃ j ≤ D, c ≤ ‖iteratedDeriv j (g l) 0‖) →
    ∃ k ≤ D, ∃ a ∈ Ioo (0:ℝ) (1/4), ∀ s : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ N : ℕ, ∃ l ≥ N, ∃ h u v, Prepared (g l) a k s B h u v

variable {d p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The equation h W = Z Y, including at the exceptional fibers. -/
def Compatible (h : ℝ) (Z : Mat d p) (Y : Rows H p) (W : Rows H d) : Prop :=
  ∀ w i, h * W i w = ∑ j, Z i j * Y j w

/-- The two output blocks are indexed by p and d. The input is ℝᵖ × H.
The first input block of the operator has columns (h I, Z), the second (Y, W). -/
structure Reduction (h : ℝ) (Z : Mat d p) (Y : Rows H p) (W : Rows H d)
    (A : Mat p p) (C : Mat d p) (L : Rows H p) : Prop where
  top : ∀ w i, Y i w = ∑ j, A i j * L j w
  bottom : ∀ w i, W i w = ∑ j, C i j * L j w
  image : ∀ j, ∃ (e : Fin p → ℝ) (w : H),
    (∀ i, A i j = h * e i + Y i w) ∧ (∀ i, C i j = (∑ l, Z i l * e l) + W i w)

/-- The smooth block estimate after preparation. The order s precedes the
upper bound B. This allows the lower-rank theorem to be requested at s. -/
def BlockStep (d p : ℕ) : Prop :=
  ∀ (k m : ℕ) (a : ℝ), a ∈ Ioo (0:ℝ) (1/4) →
    ∃ s : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (h : ℝ → ℝ) (Z : ℝ → Mat d p) (Y : ℝ → Rows H p) (W : ℝ → Rows H d),
      Split a k h → Bound (box (2*a)) s h B → Bound (box (2*a)) s Z B →
      Bound (box (2*a)) s Y B → Bound (box (2*a)) s W B →
      (∀ t ∈ box (2*a), Compatible (h t) (Z t) (Y t) (W t)) →
      ∃ (A : ℝ → Mat p p) (C : ℝ → Mat d p) (L : ℝ → Rows H p),
        Bound (box a) m A K ∧ Bound (box a) m C K ∧ Bound (box a) m L K ∧
        ∀ t ∈ box a, Reduction (h t) (Z t) (Y t) (W t) (A t) (C t) (L t)

end Submersion.Interval.Local
