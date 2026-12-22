module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Submersion.Factorization.Lift.Window

/-!
# A common small tail and the interval of a dominant derivative

Flatness supplies an entrywise acceleration bound, and bounds the first
derivatives by x. An entry of largest derivative thus provides a whole
closed interval inside the punctured domain.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ ε x d : ℝ} {F : Fin p → Fin q → ℝ → ℝ}

structure Tail (F : Fin p → Fin q → ℝ → ℝ) (δ ε : ℝ) : Prop where
  curve : RankOneCurve δ F
  pos : 0 < ε
  le : 2 * ε ≤ δ
  small : ∀ y ∈ Ioo 0 (2 * ε), ∀ i j, |F i j y| ≤ 1 ∧ |vel F i j y| ≤ 1 ∧
    |vel F i j y| ≤ y ∧ |vel (vel F) i j y| ≤ 1

theorem tail (c : RankOneCurve δ F) : ∃ ε, Tail F δ ε := by
  have zero : 0 ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr c.pos, c.pos⟩
  have near : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ i j, |F i j y| ≤ 1 ∧ |vel F i j y| ≤ 1 ∧
      |vel F i j y| ≤ y ∧ |vel (vel F) i j y| ≤ 1 := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    have r := rapid_jet isOpen_Ioo zero (c.smooth i j) (c.flat i j)
    filter_upwards [self_mem_nhdsWithin, (r 0 0).filter_mono nhdsWithin_le_nhds,
      (r 1 0).filter_mono nhdsWithin_le_nhds, (r 1 1).filter_mono nhdsWithin_le_nhds,
      (r 2 0).filter_mono nhdsWithin_le_nhds] with y hy h0 h1 hx h2
    have yp : 0 < y := hy
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.norm_eq_abs, pow_zero, pow_one,
      abs_of_pos yp] at h0 h1 hx h2
    exact ⟨h0, h1, hx, h2⟩
  obtain ⟨a, ha, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
  have ap : 0 < a := ha
  have eq : 2 * (min δ a / 2) = min δ a := by ring
  refine ⟨min δ a / 2, c, half_pos (lt_min c.pos ap), eq.le.trans (min_le_left _ _), ?_⟩
  exact fun _ hy ↦ sub (Ioo_subset_Ioo_right (eq.le.trans (min_le_right _ _)) hy)

namespace Tail

theorem double (h : Tail F δ ε) : Ioo 0 (2 * ε) ⊆ Ioo 0 δ :=
  Ioo_subset_Ioo_right h.le

theorem half (h : Tail F δ ε) : Ioo 0 ε ⊆ Ioo 0 (2 * ε) :=
  Ioo_subset_Ioo_right (by linarith [h.pos])

theorem sub (h : Tail F δ ε) : Ioo 0 ε ⊆ Ioo 0 δ := h.half.trans h.double

theorem flip (h : Tail F δ ε) : Tail (rev F) δ ε :=
  ⟨rev_curve h.curve, h.pos, h.le, fun _ hy j i ↦ h.small _ hy i j⟩

theorem accel (h : Tail F δ ε) (y) (hy : y ∈ Ioo 0 (2 * ε)) (i j) :
    |vel (vel F) i j y| ≤ 1 := (h.small y hy i j).2.2.2

theorem vel_diff (h : Tail F δ ε) {x y} (hx : x ∈ Ioo 0 (2 * ε))
    (hy : y ∈ Ioo 0 (2 * ε)) (i j) : |vel F i j y - vel F i j x| ≤ |y - x| := by
  simpa only [one_mul] using increment ordConnected_Ioo
    (fun _ hz ↦ (dv h.curve (h.double hz) i j).differentiableAt)
    (fun z hz ↦ h.accel z hz i j) hx hy

end Tail

theorem separate {s : Set ℝ} {f : ℝ → ℝ} (ord : s.OrdConnected)
    (sm : ∀ x ∈ s, DifferentiableAt ℝ f x) (lo : ∀ x ∈ s, d ≤ 2 * |deriv f x|)
    (x) (hx : x ∈ s) (y) (hy : y ∈ s) : d * |y - x| ≤ 2 * |f y - f x| := by
  have aux (a b) (ha : a ∈ s) (hb : b ∈ s) (e : a < b) :
      d * |b - a| ≤ 2 * |f b - f a| := by
    have dif : DifferentiableOn ℝ f (Icc a b) :=
      fun z hz ↦ (sm z (ord.out ha hb hz)).differentiableWithinAt
    obtain ⟨z, hz, eq⟩ := exists_deriv_eq_slope f e dif.continuousOn
      (dif.mono Ioo_subset_Icc_self)
    have h := lo z (ord.out ha hb (Ioo_subset_Icc_self hz))
    rw [eq, abs_div, ← mul_div_assoc, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e.ne'))] at h
    exact h
  rcases lt_trichotomy x y with h | h | h
  · exact aux x y hx hy h
  · simp [h]
  · rw [abs_sub_comm, abs_sub_comm (f y)]
    exact aux y x hy hx h

def band (x d : ℝ) := Icc (x - d / 4) (x + d / 4)

theorem band_mem {y : ℝ} : y ∈ band x d ↔ |y - x| ≤ d / 4 := by
  rw [abs_le, band, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

theorem center (x : ℝ) {d : ℝ} (hd : 0 < d) : x ∈ band x d := by
  rw [band_mem, sub_self, abs_zero]
  positivity

theorem Tail.window (h : Tail F δ ε) (hx : x ∈ Ioo 0 ε) (hd : 0 < d)
    {i j} (eq : |vel F i j x| = d) (hi : ∀ a k, |vel F a k x| ≤ d) :
    Window F δ (band x d) d i j := by
  have dx : d ≤ x := eq.ge.trans (h.small x (h.half hx) i j).2.2.1
  have sub : band x d ⊆ Ioo 0 (2 * ε) :=
    Icc_subset_Ioo (by linarith [hx.1]) (by linarith [hx.2, hx.1])
  have near (y) (hy : y ∈ band x d) (a k) : |vel F a k y - vel F a k x| ≤ d / 4 :=
    (h.vel_diff (h.half hx) (sub hy) a k).trans (band_mem.mp hy)
  have lo (y) (hy : y ∈ band x d) : d ≤ 2 * |vel F i j y| := by
    have b := abs_sub_abs_le_abs_sub (vel F i j x) (vel F i j y)
    rw [abs_sub_comm] at b
    linarith only [eq, near y hy i j, b, hd]
  refine ⟨h.curve, ordConnected_Icc, sub.trans h.double, hd,
    fun y hy ↦ h.accel y (sub hy), ?_, lo, separate ordConnected_Icc
      (fun y hy ↦ (df h.curve (h.double (sub hy)) i j).differentiableAt) lo⟩
  intro y hy a k
  linarith only [abs_sub_abs_le_abs_sub (vel F a k y) (vel F a k x),
    near y hy a k, hi a k, hd]

end Submersion.Factorization.Lift
