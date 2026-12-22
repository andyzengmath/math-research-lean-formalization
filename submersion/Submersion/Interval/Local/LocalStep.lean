module

public import Submersion.Interval.Local.Estimates

/-!
# Factorization for one prepared entry

The block estimate fixes its derivative order before the invocation of
the lower-rank theorem. Both orders precede every bound on the units in
the scalar preparation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {d r n m k : ℕ} {a : ℝ}

theorem prepared_case (hyp : SmoothImageFactors d r) (block : BlockStep d (width r + 1))
    (k m : ℕ) (ha : a ∈ Ioo (0:ℝ) (1/4)) :
    ∃ s : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H (d+1)) (i : Fin (d+1)) (w : H) (h u v : ℝ → ℝ),
      ‖w‖ ≤ 1 → Bound (box 1) s X 1 → (∀ t ∈ box 1, rowRank (X t) ≤ r+1) →
      Prepared (fun x ↦ X x i w) a k s B h u v →
      Factors X (1 + width r) m a K := by
  obtain ⟨q, step⟩ := block k m a ha
  have p := ha.1
  obtain ⟨l, lower⟩ := smaller hyp q (show 0 < 2*a by positivity)
  rw [show (2:ℝ)*(2*a) = 4*a by ring] at lower
  let s := max m (max q l)
  have mq : m ≤ s := le_max_left _ _
  have qs : q ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have ls : l ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨s, fun B b ↦ ?_⟩
  obtain ⟨J, _, factor⟩ := lower (residualCost s B) (residual_nonneg _ b)
  let A := max (max 1 J) (max (rowCost q B) J)
  have one : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨K, pk, use⟩ := step A (zero_le_one.trans one)
  refine ⟨max (2^m*B*K) K, pk.trans (le_max_right _ _), ?_⟩
  intro H _ _ _ X i w h u v hw bx rk P
  have sub : box (4*a) ⊆ box 1 := box_mono (by linarith [ha.2])
  have big : box (2*a) ⊆ box (4*a) := box_mono (by linarith)
  have small : box a ⊆ box (2*a) := box_mono (by linarith)
  have b4 := bx.restrict sub
  let T (t) := residual i w (X t) (u t) (h t)
  obtain ⟨D, L, fr, bd, bl⟩ := factor H T ((P.estimate b4 hw).lower ls)
    (P.rank b4 hw (fun t ht ↦ rk _ (sub ht)))
  let Z (t) := columns i w (X t) (D t)
  let Y (t) := rows i (X t) (u t) (L t)
  let W (t) := tail i (X t)
  have b2 := (b4.lower qs).restrict big
  obtain ⟨F, C, R, bf, bc, br, red⟩ := use H h Z Y W P.split
    (((P.scalar b4 hw qs qs).restrict big).weaken
      ((le_max_left _ _).trans (le_max_right _ _)))
    ((columns_bound i b2 hw bd).weaken (le_max_left _ _))
    ((rows_bound i b2 ((P.unit.lower qs).restrict big) bl).weaken (le_max_right _ _))
    ((tail_bound i b2).weaken one)
    (fun t ht ↦ compatible i w (X t) (fr.product t ht))
  have inv := (P.inverse.lower mq).restrict (small.trans big)
  have left := recover_bound i inv bf bc
  rw [Nat.add_comm 1 (width r)]
  refine ⟨_, _, ⟨left.on, br.on, ?_, ?_⟩, left, br.weaken (le_max_right _ _)⟩
  · exact fun t ht ↦ recovered_product i w (X t) (P.cancel t (big (small ht))) (red t ht)
  · intro t ht
    have mem := big (small ht)
    exact recovered_image i w (X t) (P.toMonic t mem) (P.cancel t mem)
      (fr.image t (small ht)) (red t ht)

end Submersion.Interval.Local
