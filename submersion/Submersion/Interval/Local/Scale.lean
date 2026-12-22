module

public import Submersion.Interval.Local.Calculus

/-!
# The lower-rank conclusion on a fixed smaller interval

The order of the input estimate is fixed before its upper bound is
specified. The two factors are pulled back from their common box by the
same linear change of coordinates.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

def box (a : ℝ) : Set ℝ := Ioo (-a) a

theorem box_mono {a b : ℝ} (h : a ≤ b) : box a ⊆ box b :=
  Ioo_subset_Ioo (neg_le_neg h) h

theorem inward {a : ℝ} (p : 0 < a) (x : ℝ) (hx : x ∈ box a) : a⁻¹*x ∈ box 1 := by
  rw [box, mem_Ioo, ← abs_lt, abs_mul, abs_inv, abs_of_pos p, inv_mul_lt_iff₀ p, mul_one]
  exact abs_lt.mpr hx

theorem outward {a : ℝ} (p : 0 < a) (x : ℝ) (hx : x ∈ inputDomain) :
    a*x ∈ box (2*a) := by
  rw [box, mem_Ioo, ← abs_lt, abs_mul, abs_of_pos p, mul_comm (2:ℝ)]
  exact mul_lt_mul_of_pos_left (abs_lt.mpr hx) p

theorem factor_sub : box 1 ⊆ factorDomain :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

theorem smaller {d r : ℕ} (hyp : SmoothImageFactors d r) (m : ℕ) {a : ℝ} (p : 0 < a) :
    ∃ s : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), Bound (box (2*a)) s X B →
      (∀ x ∈ box (2*a), rowRank (X x) ≤ r) →
      ∃ (C : ℝ → Mat d (width r)) (L : ℝ → Rows H (width r)),
        ImageFrame (box a) X C L ∧ Bound (box a) m C K ∧ Bound (box a) m L K := by
  obtain ⟨s, k, pk, use⟩ := hyp m
  refine ⟨s, fun B b ↦ ?_⟩
  let M := √(d:ℝ) * (max ‖a‖ 1 ^ s * B)
  let T := k * √M
  have pt : 0 ≤ T := mul_nonneg pk (Real.sqrt_nonneg _)
  refine ⟨max ‖a⁻¹‖ 1 ^ m * T, by positivity, ?_⟩
  intro H _ _ _ X bx rk
  let Y (t) := X (a*t)
  have bys := bx.zoom a (outward p)
  obtain ⟨C, L, frame, _, bound⟩ := use H Y bys.on (fun t ht ↦ rk _ (outward p t ht))
  have sub : Icc (-7/4) (7/4) ⊆ inputDomain :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨u, v, hu, hv, cost⟩ := bound M (bys.restrict sub).hs
  have bc : Bound (box 1) m C T := by
    refine ⟨fun _ h ↦ frame.left.contDiffAt (isOpen_Ioo.mem_nhds (factor_sub h)), pt, ?_⟩
    intro x hx j hj
    exact (norm_le_frob _).trans ((hu.2 x (Ioo_subset_Icc_self hx) j hj).trans
      ((le_add_of_nonneg_right hv.1).trans cost))
  have bl : Bound (box 1) m L T := by
    refine ⟨fun _ h ↦ frame.right.contDiffAt (isOpen_Ioo.mem_nhds (factor_sub h)), pt, ?_⟩
    intro x hx j hj
    exact (norm_le_hs _).trans ((hv.2 x (Ioo_subset_Icc_self hx) j hj).trans
      ((le_add_of_nonneg_left hu.1).trans cost))
  have l := bc.zoom a⁻¹ (inward p)
  have r := bl.zoom a⁻¹ (inward p)
  refine ⟨_, _, ⟨l.on, r.on, ?_, ?_⟩, l, r⟩
  · intro x hx w i
    simpa only [Y, mul_inv_cancel_left₀ p.ne'] using
      frame.product _ (factor_sub (inward p x hx)) w i
  · intro x hx j
    simpa only [Y, mul_inv_cancel_left₀ p.ne'] using
      frame.image _ (factor_sub (inward p x hx)) j

end Submersion.Interval.Local
