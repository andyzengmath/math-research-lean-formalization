module

public import Submersion.Factorization.Squares
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A continuous distance, quadratic on each complementary interval

The zero set is closed and contains both tails. A point in its complement
has a nearest zero on each side. The formula avoids differentiating the
minimum of the distances to the two endpoints.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Submersion.Factorization

structure Gaps where
  zeros : Set ℝ
  closed : IsClosed zeros
  bounded : IsCompact (closure zerosᶜ)

namespace Gaps

def ofFunction {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Gaps where
  zeros := {x | FlatAt f x}
  closed := by
    change IsClosed {x | ∀ j, iteratedDeriv j f x = 0}
    rw [ofPred_forall]
    exact isClosed_iInter fun j ↦
      isClosed_eq (hf.continuous_iteratedDeriv j (by simp)) continuous_const
  bounded := by
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra off
    apply hx
    intro j
    rw [(notMem_tsupport_iff_eventuallyEq.mp off).iteratedDeriv_eq]
    change iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) x = 0
    simp

variable (D : Gaps)

def left (x : ℝ) := sSup (D.zeros ∩ Iic x)
def right (x : ℝ) := sInf (D.zeros ∩ Ici x)

def profile (a b x : ℝ) := (x - a) * (b - x) / (b - a)

def distance (x : ℝ) := profile (D.left x) (D.right x) x

theorem left_mem (x : ℝ) : D.left x ∈ D.zeros ∩ Iic x := by
  obtain ⟨a, ha⟩ := D.bounded.bddBelow
  have ne : (D.zeros ∩ Iic x).Nonempty := by
    refine ⟨min (a-1) x, ?_, min_le_right (a-1) x⟩
    by_contra h
    have le := ha (subset_closure (show min (a-1) x ∈ D.zerosᶜ from h))
    linarith [min_le_left (a-1) x]
  exact (D.closed.inter isClosed_Iic).csSup_mem ne ⟨x, fun _ h ↦ h.2⟩

theorem right_mem (x : ℝ) : D.right x ∈ D.zeros ∩ Ici x := by
  obtain ⟨b, hb⟩ := D.bounded.bddAbove
  have ne : (D.zeros ∩ Ici x).Nonempty := by
    refine ⟨max (b+1) x, ?_, le_max_right (b+1) x⟩
    by_contra h
    have le := hb (subset_closure (show max (b+1) x ∈ D.zerosᶜ from h))
    linarith [le_max_left (b+1) x]
  exact (D.closed.inter isClosed_Ici).csInf_mem ne ⟨x, fun _ h ↦ h.2⟩

theorem le_left {x y : ℝ} (hy : y ∈ D.zeros) (le : y ≤ x) : y ≤ D.left x :=
  le_csSup ⟨x, fun _ h ↦ h.2⟩ ⟨hy, le⟩

theorem right_le {x y : ℝ} (hy : y ∈ D.zeros) (le : x ≤ y) : D.right x ≤ y :=
  csInf_le ⟨x, fun _ h ↦ h.2⟩ ⟨hy, le⟩

theorem inside {x : ℝ} (hx : x ∉ D.zeros) : D.left x < x ∧ x < D.right x :=
  ⟨lt_of_le_of_ne (D.left_mem x).2 fun e ↦ hx (e ▸ (D.left_mem x).1),
    lt_of_le_of_ne (D.right_mem x).2 fun e ↦ hx (e.symm ▸ (D.right_mem x).1)⟩

theorem zero {x : ℝ} (hx : x ∈ D.zeros) : D.distance x = 0 := by
  have e := le_antisymm (show D.left x ≤ x from (D.left_mem x).2) (D.le_left hx le_rfl)
  simp [distance, profile, e]

theorem pos {x : ℝ} (hx : x ∉ D.zeros) : 0 < D.distance x := by
  obtain ⟨l, r⟩ := D.inside hx
  exact div_pos (mul_pos (sub_pos.mpr l) (sub_pos.mpr r)) (sub_pos.mpr (l.trans r))

theorem nonneg (x : ℝ) : 0 ≤ D.distance x := by
  by_cases h : x ∈ D.zeros
  · exact (D.zero h).ge
  · exact (D.pos h).le

theorem upper (x : ℝ) :
    D.distance x ≤ x - D.left x ∧ D.distance x ≤ D.right x - x := by
  by_cases h : x ∈ D.zeros
  · rw [D.zero h]
    exact ⟨sub_nonneg.mpr (D.left_mem x).2, sub_nonneg.mpr (D.right_mem x).2⟩
  obtain ⟨l, r⟩ := D.inside h
  unfold distance profile
  rw [div_le_iff₀ (sub_pos.mpr (l.trans r)), div_le_iff₀ (sub_pos.mpr (l.trans r))]
  constructor <;> nlinarith [sq_nonneg (x - D.left x), sq_nonneg (D.right x - x)]

theorem near (x : ℝ) : ∃ y ∈ D.zeros, ‖x - y‖ ≤ 2 * D.distance x := by
  by_cases h : x ∈ D.zeros
  · exact ⟨x, h, by simp [D.zero h]⟩
  obtain ⟨l, r⟩ := D.inside h
  unfold distance profile
  have p := sub_pos.mpr (l.trans r)
  rcases le_total (x - D.left x) (D.right x - x) with le | le
  · refine ⟨D.left x, (D.left_mem x).1, ?_⟩
    rw [Real.norm_of_nonneg (sub_nonneg.mpr l.le), ← mul_div_assoc, le_div_iff₀ p]
    nlinarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr l.le)]
  · refine ⟨D.right x, (D.right_mem x).1, ?_⟩
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr r), ← mul_div_assoc, le_div_iff₀ p]
    nlinarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr r.le)]

theorem local_profile {x : ℝ} (hx : x ∉ D.zeros) :
    D.distance =ᶠ[𝓝 x] profile (D.left x) (D.right x) := by
  obtain ⟨l, r⟩ := D.inside hx
  filter_upwards [Ioo_mem_nhds l r] with t ht
  have L : D.left t = D.left x := by
    refine le_antisymm ?_ (D.le_left (D.left_mem x).1 ht.1.le)
    rcases le_total (D.left t) x with le | ge
    · exact D.le_left (D.left_mem t).1 le
    · exact (not_le.mpr ht.2
        ((D.right_le (D.left_mem t).1 ge).trans (D.left_mem t).2)).elim
  have R : D.right t = D.right x := by
    refine le_antisymm (D.right_le (D.right_mem x).1 ht.2.le) ?_
    rcases le_total x (D.right t) with le | ge
    · exact D.right_le (D.right_mem t).1 le
    · exact (not_le.mpr ht.1
        ((D.right_mem t).2.trans (D.le_left (D.right_mem t).1 ge))).elim
  rw [distance, L, R]

theorem smooth {x : ℝ} (hx : x ∉ D.zeros) : ContDiffAt ℝ ∞ D.distance x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (D.local_profile hx)
  unfold profile
  exact ((contDiffAt_id.sub contDiffAt_const).mul
    (contDiffAt_const.sub contDiffAt_id)).div_const _

theorem continuous : Continuous D.distance := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ D.zeros
  · apply Metric.continuousAt_iff.mpr
    intro ε he
    refine ⟨ε, he, fun {t} ht ↦ ?_⟩
    rw [D.zero hx, dist_zero_right, Real.norm_of_nonneg (D.nonneg _)]
    rw [Real.dist_eq] at ht
    rcases le_total x t with le | ge
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at ht
      exact (D.upper t).1.trans_lt ((sub_le_sub_left (D.le_left hx le) t).trans_lt ht)
    · rw [abs_of_nonpos (sub_nonpos.mpr ge)] at ht
      exact (D.upper t).2.trans_lt (by linarith [D.right_le hx ge])
  · exact (D.smooth hx).continuousAt

theorem compact_level {b : ℝ} (hb : 0 < b) : IsCompact {x | b ≤ D.distance x} := by
  refine D.bounded.of_isClosed_subset (isClosed_le continuous_const D.continuous) ?_
  intro x hx
  apply subset_closure
  intro h
  exact (hb.trans_le hx).ne (D.zero h).symm

end Gaps

end Submersion.Factorization
