module

public import Submersion.Interval.Preparation.Step

/-!
# A quantitative scalar preparation on one real box

The extracted quotient stays close, throughout the box, to the
iterated division at zero of the same order. This controls its
reciprocal on a radius chosen before the requested derivative order.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a r c η B : ℝ} {k : ℕ}

theorem factor (ha : a ∈ Ioo (0:ℝ) (1/4)) (hr : r ∈ Ioc (0:ℝ) a)
    (s k : ℕ) (pb : 0 ≤ B) (pc : 0 < c) (pe : 0 < η) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 ≤ K ∧
      ∀ f : ℝ → ℝ, Bound (box (2*a)) (s+k+2) f B → LowerSmall k τ f →
        c ≤ ‖cut 0 k f 0‖ →
        ∃ h v : ℝ → ℝ, Split r k h ∧ Bound (box (2*a)) s v K ∧
          (∀ x ∈ box (2*a), f x = h x * v x) ∧
           ∀ x ∈ box (2*a), ‖cut 0 k f x - v x‖ ≤ η := by
  induction k using Nat.strong_induction_on generalizing B c η with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      refine ⟨1, B, one_pos, pb, ?_⟩
      intro f bf _ _
      exact ⟨fun _ ↦ 1, f, .one, bf.lower (by omega), fun _ _ ↦ (one_mul _).symm,
        fun _ _ ↦ by simpa [cut_zero] using pe.le⟩
    have pk := Nat.pos_of_ne_zero hk
    obtain ⟨L, pl, peel⟩ := step ha hr pb pc s pk
    choose! tol bound pt nonneg solve using fun j hj ↦ ih j hj pl (half_pos pc) (half_pos pe)
    have ne := Finset.nonempty_range_iff.mpr hk
    obtain ⟨lo, hlo, minTol⟩ := Finset.exists_min_image _ tol ne
    obtain ⟨hi, hhi, maxBound⟩ := Finset.exists_max_image _ bound ne
    let gap := min (c/2) (min (η/2) (tol lo/2))
    have good : 0 < gap := lt_min (half_pos pc) (lt_min (half_pos pe)
      (half_pos (pt lo (Finset.mem_range.mp hlo))))
    obtain ⟨τ, pτ, run⟩ := peel gap good
    refine ⟨min τ gap, bound hi, lt_min pτ good, nonneg hi (Finset.mem_range.mp hhi), ?_⟩
    intro f bf low big
    obtain ⟨j, hj, q, bq, close, restore⟩ := run f bf
      (fun i h ↦ (low i h).trans (min_le_left _ _)) big
    have mem := center_mem (by linarith [ha.1] : 0 < 2*a)
    have jm := Finset.mem_range.mpr hj
    have qlow : LowerSmall j (tol j) q := by
      intro i h
      have prev := (low (i+(k-j)) (by omega)).trans (min_le_right τ gap)
      have delta := close i h.le 0 mem
      rw [norm_sub_rev] at delta
      have le : gap ≤ tol lo/2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [norm_le_norm_sub_add (cut 0 i q 0) (cut 0 (i+(k-j)) f 0),
        delta, prev, le, minTol j jm]
    have qbig : c/2 ≤ ‖cut 0 j q 0‖ := by
      have e := close j le_rfl 0 mem
      rw [Nat.add_sub_of_le hj.le] at e
      have le : gap ≤ c/2 := min_le_left _ _
      linarith only [norm_sub_norm_le (cut 0 k f 0) (cut 0 j q 0), big, le, e]
    obtain ⟨h, v, split, bv, eq, acc⟩ := solve j hj q bq qlow qbig
    obtain ⟨P, sp, val⟩ := restore h v split eq
    refine ⟨P, v, sp, bv.weaken (maxBound j jm), val, ?_⟩
    intro x hx
    have le : gap ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
    have e := close j le_rfl x hx
    rw [Nat.add_sub_of_le hj.le] at e
    have tri := dist_triangle (cut 0 k f x) (cut 0 j q x) (v x)
    simp only [dist_eq_norm] at tri
    exact tri.trans ((add_le_add e (acc x hx)).trans (by linarith only [le]))

theorem controlled (pc : 0 < c) (k : ℕ) :
    ∃ a ∈ Ioo (0:ℝ) (1/4), ∀ s : ℕ, ∃ τ K : ℝ, 0 < τ ∧ 0 ≤ K ∧
      ∀ f : ℝ → ℝ, Bound (box 1) (s+k+2) f 1 → LowerSmall k τ f →
        c ≤ ‖cut 0 k f 0‖ → ∃ h u v, Prepared f a k s K h u v := by
  let a := min (1/16) (c/16)
  have pa : 0 < a := lt_min (by norm_num) (by positivity)
  have sm : a ≤ 1/16 := min_le_left _ _
  have le : 4*a ≤ c/4 := by linarith [show a ≤ c/16 from min_le_right _ _]
  have dom : 2*a ∈ Ioo (0:ℝ) (1/4) := ⟨by linarith, by linarith⟩
  refine ⟨a, ⟨pa, by linarith⟩, ?_⟩
  intro s
  obtain ⟨τ, K, pτ, pk, prep⟩ := factor dom (show a ∈ Ioc (0:ℝ) (2*a) from
    ⟨pa, by linarith⟩) s k zero_le_one pc (show 0 < c/4 by positivity)
  rw [show 2 * (2*a) = 4*a by ring] at prep
  refine ⟨τ, max K (invCost K (c/2) s), pτ, pk.trans (le_max_left _ _), ?_⟩
  intro f bf low big
  have sub := box_mono (by linarith : 4*a ≤ 1)
  obtain ⟨h, v, split, bv, eq, close⟩ := prep f (bf.restrict sub) low big
  have floor (x) (hx : x ∈ box (4*a)) : c/2 ≤ ‖v x‖ := by
    have lip := cut_lip bf zero_lt_one (sub hx) (j := k) (by omega)
    have abs : ‖x‖ ≤ c/4 := (Real.norm_eq_abs _).le.trans ((abs_lt.mpr hx).le.trans le)
    rw [norm_sub_rev] at lip
    linarith only [lip, norm_sub_norm_le (cut 0 k f 0) (cut 0 k f x), big, abs,
      norm_sub_norm_le (cut 0 k f x) (v x), close x hx]
  have nz (x) (hx : x ∈ box (4*a)) := norm_pos_iff.mp ((half_pos pc).trans_le (floor x hx))
  refine ⟨h, fun x ↦ (v x)⁻¹, v, split, (bv.inv (half_pos pc) floor).weaken
    (le_max_right _ _), bv.weaken (le_max_left _ _), ?_, fun x hx ↦ mul_inv_cancel₀ (nz x hx)⟩
  intro x hx
  rw [eq x hx, mul_comm (h x), inv_mul_cancel_left₀ (nz x hx)]

end Submersion.Interval.Local.Preparation
