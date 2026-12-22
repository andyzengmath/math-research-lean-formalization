module

public import Submersion.Interval.Rational.Support

/-!
# Reduction to Hilbert inputs of dimension at most kp

Restriction and orthogonal projection are contractions. Hence neither
the required derivative order nor any of the bounds change.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

open Module

variable {H E : Type} [NormedAddCommGroup H] [NormedAddCommGroup E]
  {p d k m : ℕ} {I : Set ℝ} {B : ℝ}

section

variable [NormedSpace ℝ H] [NormedSpace ℝ E]

def pull (T : E →L[ℝ] H) (Y : Rows H p) : Rows E p := fun i ↦ Y i ∘L T

theorem pull_bound {Y : ℝ → Rows H p} (b : Bound I m Y B) (T : E →L[ℝ] H)
    (c : ‖T‖ ≤ 1) : Bound I m (fun t ↦ pull T (Y t)) B :=
  Bound.pi b.jets.1 fun i ↦ (b.coord i).linear (T.precomp ℝ) fun f ↦
    (f.opNorm_comp_le T).trans (mul_le_of_le_one_right (norm_nonneg _) c)

theorem pull_below {Y : ℝ → Rows H p} (b : Below k Y) (T : E →L[ℝ] H) :
    Below k (fun t ↦ pull T (Y t)) := by
  induction b with
  | zero => exact Below.zero
  | succ c _ ih => exact Below.succ (pull T c) ih

theorem pull_compatible {h : ℝ} {Z : Mat d p} {Y : Rows H p} {W : Rows H d}
    (com : Compatible h Z Y W) (T : E →L[ℝ] H) :
    Compatible h Z (pull T Y) (pull T W) := fun w ↦ com (T w)

end

variable [InnerProductSpace ℝ H]

theorem extend {h : ℝ} {Z : Mat d p} {Y : Rows H p} {W : Rows H d}
    {S : Submodule ℝ H} [FiniteDimensional ℝ S] {A G : Mat p p} {C : Mat d p} {L : Rows S p}
    (y : Sees S Y) (w : Sees S W)
    (frame : BlockFrame h Z (pull S.subtypeL Y) (pull S.subtypeL W) A C G L) :
    BlockFrame h Z Y W A C G (pull S.orthogonalProjectionOnto L) := by
  constructor
  · intro e x
    rw [← y.project x]
    exact frame.top e (S.orthogonalProjectionOnto x)
  · intro e x
    rw [← w.project x]
    exact frame.bottom e (S.orthogonalProjectionOnto x)
  · intro j
    obtain ⟨e, x, top, bot⟩ := frame.image j
    exact ⟨e, x.val, top, bot⟩

/-- The finite-dimensional block problem in coordinates adapted to the right
input. The order precedes B and the constants precede the chosen subspace. -/
def FiniteBlocks (d p : ℕ) : Prop :=
  ∀ (k m : ℕ) (a : ℝ), a ∈ Ioo (0:ℝ) (1/4) →
    ∃ s : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
      finrank ℝ H ≤ k*p →
    ∀ (h : ℝ → ℝ) (Z : ℝ → Mat d p) (Y : ℝ → Rows H p) (W : ℝ → Rows H d),
      Split a k h → Below k Z → Below k Y →
      Bound (box (2*a)) s h B → Bound (box (2*a)) s Z B →
      Bound (box (2*a)) s Y B → Bound (box (2*a)) s W B →
      (∀ t ∈ box (2*a), Compatible (h t) (Z t) (Y t) (W t)) →
      ∃ (A : ℝ → Mat p p) (C : ℝ → Mat d p) (G : ℝ → Mat p p) (L : ℝ → Rows H p),
        Bound (box a) m A K ∧ Bound (box a) m C K ∧
        Bound (box a) m G K ∧ Bound (box a) m L K ∧
        ∀ t ∈ box a, BlockFrame (h t) (Z t) (Y t) (W t) (A t) (C t) (G t) (L t)

theorem compress (finite : FiniteBlocks d p) : RationalBlocks d p := by
  intro k m a ha
  obtain ⟨s, order⟩ := finite k m a ha
  refine ⟨s, fun B b ↦ ?_⟩
  obtain ⟨K, c, solve⟩ := order B b
  refine ⟨K, c, ?_⟩
  intro H _ _ _ h Z Y W split lz ly bh bz bys bw com
  obtain ⟨S, fs, dim, sees⟩ := polynomial_support ly
  obtain ⟨A, C, G, L, ba, bc, bg, bl, fr⟩ := solve S dim h Z _ _ split lz
    (pull_below ly S.subtypeL) bh bz
    (pull_bound bys _ S.norm_subtypeL_le) (pull_bound bw _ S.norm_subtypeL_le)
    (fun t ht ↦ pull_compatible (com t ht) S.subtypeL)
  have sub : box a ⊆ box (2*a) := box_mono (by linarith [ha.1])
  exact ⟨A, C, G, _, ba, bc, bg, pull_bound bl _ S.orthogonalProjectionOnto_norm_le,
    fun t ht ↦ extend (sees t) (lower_support split bw com sees t (sub ht)) (fr t ht)⟩

end Submersion.Interval.Local.Rational
