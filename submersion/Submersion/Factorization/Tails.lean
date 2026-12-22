module

public import Submersion.Factorization.Division

/-!
# Rapid first jets from bounded lifts

All estimates hold on the same tail for the same factor. We cut off on the
negative side and verify differentiability and continuity of the derivative
at the endpoint.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Submersion.Factorization

def BoundedFactor (δ : ℝ) (a : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ a (Ioo 0 δ) ∧
  ∃ C : ℝ, ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖a x‖ ≤ C ∧ ‖deriv a x‖ ≤ C

def RapidFactor (δ : ℝ) (a : ℝ → ℝ) : Prop :=
  (∀ x ≤ 0, a x = 0) ∧ ContDiffOn ℝ ∞ a (Ioo 0 δ) ∧
    ContDiffOn ℝ 1 a (Ioo (-δ) δ) ∧ Rapid a ∧ Rapid (deriv a)

theorem bounded_of_smooth {δ : ℝ} (pos : 0 < δ) {a : ℝ → ℝ}
    (h : ContDiffOn ℝ ∞ a (Ioo (-δ) δ)) : BoundedFactor δ a := by
  have mem := isOpen_Ioo.mem_nhds (show 0 ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr pos, pos⟩)
  have d := h.deriv_of_isOpen isOpen_Ioo (show ∞ + 1 ≤ ∞ by simp)
  have c := (h.contDiffAt mem).continuousAt.norm.add (d.contDiffAt mem).continuousAt.norm
  refine ⟨h.mono (Ioo_subset_Ioo_left (neg_nonpos.mpr pos.le)), ‖a 0‖ + ‖deriv a 0‖ + 1, ?_⟩
  filter_upwards [(c.eventually (gt_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds]
    with x hx
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hx.le,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hx.le⟩

/-- Zero extension of the weighted lift. -/
def scaled (r a : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then r x * a x else 0

private theorem scaled_rapid {r a : ℝ → ℝ} (h : Rapid r) {C : ℝ}
    (hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖a x‖ ≤ C) : Rapid (scaled r a) := by
  intro n
  have c : ContinuousAt (fun x : ℝ ↦ ‖x‖ * C) 0 := by fun_prop
  have small : ∀ᶠ x : ℝ in 𝓝 0, ‖x‖ * C < 1 :=
    c.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ * C < 1))
  filter_upwards [h (n+1), eventually_nhdsWithin_iff.mp hb, small] with t ht ha hc
  unfold scaled
  split
  · rename_i pos
    rw [norm_mul]
    refine (mul_le_mul ht (ha pos) (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hc.le
  · rw [norm_zero]
    positivity

theorem scaled_factor {δ : ℝ} (pos : 0 < δ) {r a : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (fr : FlatAt r 0) (ha : BoundedFactor δ a) :
    RapidFactor δ (scaled r a) := by
  obtain ⟨smooth, C, hb⟩ := ha
  have posEq {x : ℝ} (hx : 0 < x) : scaled r a =ᶠ[𝓝 x] (fun y ↦ r y * a y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_left hy
  have negEq {x : ℝ} (hx : x < 0) : scaled r a =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact ite_eq_right (not_lt_of_ge (le_of_lt hy))
  have zero (x) (hx : x ≤ 0) : scaled r a x = 0 := ite_eq_right (not_lt_of_ge hx)
  have hs : ContDiffOn ℝ ∞ (scaled r a) (Ioo 0 δ) :=
    (hr.contDiffOn.mul smooth).congr fun _ hx ↦ ite_eq_left hx.1
  have fast := rapid_jet isOpen_univ (mem_univ 0) hr.contDiffOn fr
  have h0 : Rapid r := by simpa using fast 0
  have h1 : Rapid (deriv r) := by simpa using fast 1
  have hv := scaled_rapid h0 (hb.mono fun _ h ↦ h.1)
  have hd : Rapid (deriv (scaled r a)) := by
    have v := scaled_rapid h1 (a := a) (hb.mono fun _ h ↦ h.1)
    have w := scaled_rapid h0 (a := deriv a) (hb.mono fun _ h ↦ h.2)
    have sum := rapid_iff.mpr (fun n ↦ (rapid_iff.mp v n).add (rapid_iff.mp w n))
    intro n
    filter_upwards [sum n, gt_mem_nhds pos] with x h hx
    rcases lt_trichotomy x 0 with lt | rfl | gt
    · rw [(negEq lt).deriv_eq, deriv_const', norm_zero]
      positivity
    · rw [hv.hasDerivAt.deriv, norm_zero]
      positivity
    · have da := (smooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨gt, hx⟩)).differentiableAt (by simp)
      rw [(posEq gt).deriv_eq, deriv_fun_mul (hr.differentiable (by simp) x) da]
      simpa only [scaled, ite_eq_left gt] using h
  refine ⟨zero, hs, ?_, hv, hd⟩
  have off : ContDiffOn ℝ ∞ (scaled r a) (Ioo (-δ) δ \ {0}) := by
    intro x hx
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx.2) with lt | gt
    · exact (contDiffAt_const.congr_of_eventuallyEq (negEq lt)).contDiffWithinAt
    · exact (hs.contDiffAt (isOpen_Ioo.mem_nhds ⟨gt, hx.1.2⟩)).contDiffWithinAt
  apply extend_order (m := 1) isOpen_Ioo off
  intro j hj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · simpa using hv
  · simpa using hd

theorem RapidFactor.firstJet {δ : ℝ} {a : ℝ → ℝ} (ha : RapidFactor δ a) :
    a 0 = 0 ∧ deriv a 0 = 0 :=
  ⟨ha.2.2.2.1.zero, ha.2.2.2.2.zero⟩

end Submersion.Factorization
