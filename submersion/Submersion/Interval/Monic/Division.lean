module

public import Submersion.Interval.Monic.Quadratic

/-!
# Uniform monic division with loss equal to the degree

Constants are selected by strong induction on the degree, before the
factorization, the locations of any roots and the Banach target.
The two alternatives at a given degree use the same bound.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

theorem monic_division : MonicDivision := by
  intro a ha k m
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B p
    cases k with
    | zero =>
      refine ⟨B, p, ?_⟩
      intro V _ _ _ h f split bf
      cases split with
      | one => exact ⟨f, _, bf, Bound.zero p, Below.zero, by simp⟩
    | succ k =>
      obtain ⟨J, pj, realStep⟩ := ih k (Nat.lt_succ_self k) B p
      obtain ⟨A, pa, quadStep⟩ := quadratic_division ha (m+k.pred) p
      obtain ⟨K, _, next⟩ := ih k.pred (Nat.lt_succ_of_le (Nat.pred_le _)) A pa
      let R := max J (B + 2^m * 2 * J)
      let S := max K (A + 2^m * quadCost m * K)
      refine ⟨max R S, (pj.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
      intro V _ _ _ h f split bf
      cases split with
      | @linear k' g z hz tail =>
        have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
        have first : Bound (box (2*a)) (m+k) (divided z f) B := bf.divided_bound center
        obtain ⟨q, r, bq, br, deg, val⟩ := realStep V g _ tail first
        have fz : ‖f z‖ ≤ B := by simpa using bf.jets.2 z center 0 (Nat.zero_le _)
        have rest := (constant_bound m fz).add ((linear_bound ha hz m).smul br)
        refine ⟨q, fun t ↦ f z + (t-z) • r t,
          bq.weaken ((le_max_left _ _).trans (le_max_left _ _)),
          rest.weaken ((le_max_right _ _).trans (le_max_left _ _)),
          (Below.const _ k).add (deg.shifted z), ?_⟩
        intro t ht
        rw [sub_eq_iff_eq_add.mp (sub_eq_smul bf.on center ht), val t ht, smul_add,
          mul_smul, add_assoc, add_comm _ (f z)]
      | @quadratic k' g z b hz hb tail =>
        obtain ⟨u, v, bu, bv, dv, eq⟩ := quadStep z b hz hb V f bf
        obtain ⟨q, r, bq, br, deg, val⟩ := next V g u tail bu
        have rest := (bv.lower (Nat.le_add_right m k')).add ((quad_bound ha hz hb m).smul br)
        refine ⟨q, fun t ↦ v t + quad z b t • r t,
          bq.weaken ((le_max_left _ _).trans (le_max_right _ _)),
          rest.weaken ((le_max_right _ _).trans (le_max_right _ _)),
          (dv.raise (by omega : 2 ≤ k'+2)).add (deg.quadratic z b), ?_⟩
        intro t ht
        rw [eq t ht, val t ht, smul_add, mul_smul, add_assoc, add_comm _ (v t)]
        rfl

theorem finite_type_of_rational (prepare : ScalarPreparation)
    (rational : ∀ d r, r ≤ d → RationalBlocks d (width r + 1)) : FiniteTypeStep :=
  finite_type_step prepare monic_division rational

theorem smooth_image_of_rational (prepare : ScalarPreparation)
    (rational : ∀ d r, r ≤ d → RationalBlocks d (width r + 1))
    (family : FiniteOrderStep) (d r : ℕ) (le : r ≤ d) : SmoothImageFactors d r :=
  smooth_image prepare monic_division rational family d r le

end Submersion.Interval.Local
