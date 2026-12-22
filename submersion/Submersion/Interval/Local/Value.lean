module

public import Submersion.Interval.Local.Pivot

/-!
# Local factorization detected by a nonzero value

This is the order-zero case of the finite-type step. Neither the physical
interval nor the requested derivative bound depends on the Hilbert space,
the input or the size of the rank drop.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {d r n m : ℕ}

/-- Local conclusions measured in coordinate norms with a shared bound. -/
def Factors (X : ℝ → Rows H d) (n m : ℕ) (a K : ℝ) : Prop :=
  ∃ (C : ℝ → Mat d n) (L : ℝ → Rows H n), ImageFrame (box a) X C L ∧
    Bound (box a) m C K ∧ Bound (box a) m L K

def ValueCase (d r n : ℕ) : Prop :=
  ∀ m : ℕ, ∀ c : ℝ, 0 < c →
    ∃ s : ℕ, ∃ a ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), Bound (box 1) s X 1 →
      (∀ t ∈ box 1, rowRank (X t) ≤ r) →
      c ≤ hsNorm (X 0) → Factors X n m a K

theorem value_case (hyp : SmoothImageFactors d r) : ValueCase (d+1) (r+1) (1 + width r) := by
  rw [Nat.add_comm 1 (width r)]
  intro m c pc
  obtain ⟨e, pe, detect⟩ := detector (d+1) pc
  let a := min 1 e / 2
  have pa : 0 < a := half_pos (lt_min one_pos pe)
  have small : 2*a ≤ min 1 e := by unfold a; linarith
  have small' := small.trans (min_le_left _ _)
  obtain ⟨s, fit⟩ := smaller hyp m pa
  obtain ⟨B, b, run⟩ := fit (schurCost s e) (schur_nonneg _ pe)
  let K := max (max 1 B) (max (pivotCost m e) B)
  refine ⟨max (max s m) 1, a, ⟨pa, by linarith⟩, K, ?_, ?_⟩
  · exact (b.trans (le_max_right _ _)).trans (le_max_left _ _)
  intro H _ _ _ X bx rk h
  obtain ⟨i, w, hw, det⟩ := detect H (X 0) h
  have floor := stable bx (by omega) hw det small
  have nz (x) (hx : x ∈ box (2*a)) := norm_pos_iff.mp (pe.trans_le (floor x hx))
  have input := bx.restrict (box_mono small')
  let S (t) := schur i w (X t)
  have rs (t) (ht : t ∈ box (2*a)) : rowRank (S t) ≤ r :=
    Nat.le_of_lt_succ ((schur_rank i w (X t) (nz t ht)).trans_le (rk t (box_mono small' ht)))
  obtain ⟨D, L, frame, bd, bl⟩ := run H S
    (schur_bound (input.lower (by omega)) hw pe floor) rs
  have sub : box a ⊆ box (2*a) := box_mono (by linarith)
  have low : Bound (box a) m X 1 := (input.restrict sub).lower (by omega)
  have leftEst := (left_bound i low hw bd).weaken (le_max_left _ (max (pivotCost m e) B))
  have rightEst := (right_bound low hw pe (fun t ht ↦ floor t (sub ht)) bl).weaken
    (le_max_right (max 1 B) _)
  refine ⟨_, _, ⟨leftEst.on, rightEst.on, ?_, ?_⟩, leftEst, rightEst⟩
  · exact fun t ht ↦ restore_product i w (X t) (nz _ (sub ht)) (D t) (L t) (frame.product t ht)
  · exact fun t ht ↦ restore_image i w (X t) (nz _ (sub ht)) (D t) (frame.image t ht)

/-- Change back to the two norms in the statement of the paper. -/
theorem Factors.measured {X : ℝ → Rows H d} {a K : ℝ} (F : Factors X n m a K) :
    ∃ (C : ℝ → Mat d n) (L : ℝ → Rows H n),
      ImageFrame (box a) X C L ∧
      ∃ u v, JetBound frobenius C (box a) m u ∧ JetBound hsNorm L (box a) m v ∧
        u + v ≤ Assembly.conversion d n * K := by
  obtain ⟨C, L, h, bc, bl⟩ := F
  exact ⟨C, L, h, _, _, bc.frob, bl.hs, by rw [Assembly.conversion, add_mul]⟩

theorem unit_bound {X : ℝ → Rows H d} (s : ContDiffOn ℝ ∞ X (box 1))
    (b : JetBound hsNorm X (box 1) m 1) : Bound (box 1) m X 1 :=
  ⟨fun _ h ↦ s.contDiffAt (isOpen_Ioo.mem_nhds h), zero_le_one,
    fun x hx j hj ↦ (norm_le_hs _).trans (b.2 x hx j hj)⟩

theorem value_finite_type (hyp : SmoothImageFactors d r) (M : ℕ) {c : ℝ} (p : 0 < c) :
    ∃ s : ℕ, ∃ a ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H (d+1)), ContDiffOn ℝ ∞ X (box 1) →
      (∀ t ∈ box 1, rowRank (X t) ≤ r+1) → JetBound hsNorm X (box 1) s 1 →
      c ≤ hsNorm (X 0) →
      ∃ (C : ℝ → Mat (d+1) (1 + width r)) (L : ℝ → Rows H (1 + width r)),
        ImageFrame (box a) X C L ∧
        ∃ u v, JetBound frobenius C (box a) M u ∧ JetBound hsNorm L (box a) M v ∧
          u + v ≤ K := by
  obtain ⟨s, a, ha, k, pk, run⟩ := value_case hyp M c p
  refine ⟨s, a, ha, Assembly.conversion (d+1) (1 + width r) * k, ?_, ?_⟩
  · unfold Assembly.conversion
    positivity
  intro H _ _ _ X sm rk b det
  exact (run H X (unit_bound sm b) rk det).measured

end Submersion.Interval.Local
