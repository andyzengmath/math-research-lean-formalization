module

public import Submersion.Interval.Fractions.LineProduct

/-!
# Uniform removal for all nearby real linear factors

At a genuine root the loss is one. For exterior roots use the degree
of accuracy 2(m+1) in the product, then cut at distance to the power m+1.
All degree and norm bounds precede the choice of the center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational

variable {a : ℝ} {b q r : ℕ}

theorem exterior_root (ha : 0 < a) : Removal a b q r (Exterior a) := by
  intro m
  let n := (m+1)*2
  have mn : m ≤ n := by unfold n; omega
  have ns : n ≤ n+(n+1) := by omega
  refine ⟨n+(n+1), mn.trans ns, ?_⟩
  intro D B pb
  let A := lineExpansionCost n B
  let C := constantCost n r A B
  let K := max (lineLeftCost m r A B) (lineRightCost m r b A B C)
  have pa : 0 ≤ A := lineExpansionCost_nonneg n pb
  have pc : 0 ≤ C := by unfold C constantCost productCost; positivity
  have pk : 0 ≤ K := by
    have v := invLineCost_nonneg m
    have d := dim_nonneg r
    exact le_trans (by unfold lineLeftCost productCost; positivity) (le_max_left _ _)
  refine ⟨degreeCost r D, K, pk, ?_⟩
  rintro _ Z Y W ⟨z, hz, out, rfl⟩ regZ regY bz by' bw eq
  obtain ⟨c, h⟩ := closest ha hz
  obtain ⟨G, U, bg, u⟩ := line_expansion (m := n) ha h out bz
  obtain ⟨H, V, bh, v⟩ := line_expansion (m := n) ha h out by'
  have p := h.positive out
  have small : ‖mix U V‖ ≤ C * (|z-c|^(m+1))^2 := by
    rw [← pow_mul]
    exact constant_product ha h (bz.lower ns) (by'.lower ns) (bw.lower ns) bg bh u v eq
  obtain ⟨P, bound, idem, left, right⟩ := cut_matrix U V (pow_pos p (m+1)) pc small
  have l := left_quotient ha h out (bz.lower (mn.trans ns)) (bg.lower mn) u bound left
  have t := right_quotient (b := b) ha h out (by'.lower (mn.trans ns)) (bh.lower mn)
    v bound right
  exact frame_off ha (.linear z hz) (fun x hx ↦ abs_pos.mp (p.trans_le (h.lower x hx)))
    regZ regY bw (left_entries P z) (right_entries P z)
    (fun x _ ↦ complementary idem z x) eq
    (l.weaken (le_max_left _ _)) (t.weaken (le_max_right _ _))

theorem real_lines (ha : 0 < a) : Removal a b q r (Lines a) := by
  refine (real_root ha).cases (exterior_root ha) ?_
  rintro _ ⟨z, hz, rfl⟩
  by_cases h : z ∈ window a
  · exact .inl ⟨z, h, rfl⟩
  exact .inr ⟨z, hz, h, rfl⟩

end Submersion.Interval.Fractions
