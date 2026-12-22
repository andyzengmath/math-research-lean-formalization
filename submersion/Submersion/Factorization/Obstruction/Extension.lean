module

public import Submersion.Factorization.Obstruction.Velocity

/-!
# Rapid values and slopes and the first-order zero extension
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Compatibility Lift

variable {p q : ℕ} {F : Fin p → Fin q → ℝ → ℝ} {δ x : ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ}

structure Realization (δ : ℝ) (F : Fin p → Fin q → ℝ → ℝ) (n : Fin p → ℝ → ℝ)
    (m : Fin q → ℝ → ℝ) : Prop where
  pos : 0 < δ
  form : Form F δ height n m
  left : ∀ t ∈ Ioo 0 δ, speed n t = U t
  right : ∀ t ∈ Ioo 0 δ, speed m t = V t
  zero : ∀ i j t, t ≤ 0 → F i j t = 0

theorem Realization.mass (d : Realization δ F n m) : Rapid (mag F) := by
  intro N
  filter_upwards [height_rapid N, gt_mem_nhds d.pos] with x hx lt
  rcases le_or_gt x 0 with l | l
  · simp [mag, energy, d.zero _ _ x l]
  rwa [d.form.magnitude ⟨l,lt⟩]

theorem Realization.entry (d : Realization δ F n m) (i j) : Rapid (F i j) := by
  intro N
  filter_upwards [d.mass N] with x hx
  exact (entry_le F x i j).trans ((le_abs_self _).trans hx)

theorem Realization.off (d : Realization δ F n m) (i j) (lt : x < 0) :
    F i j =ᶠ[𝓝 x] fun _ ↦ 0 :=
  (gt_mem_nhds lt).mono fun t ht ↦ d.zero i j t ht.le

theorem Realization.velocity (d : Realization δ F n m) : Rapid (mag (vel F)) := by
  intro N
  filter_upwards [envelope_rapid N, gt_mem_nhds d.pos] with x hx lt
  rcases lt_trichotomy x 0 with n | rfl | p
  · have e (i j) : vel F i j x = 0 := (d.off i j n).deriv_eq.trans (deriv_const x 0)
    simp [mag, energy, e]
  · have e (i j) : vel F i j 0 = 0 := (d.entry i j).hasDerivAt.deriv
    simp [mag, energy, e]
  have inI : x ∈ Ioo 0 δ := ⟨p, lt⟩
  rw [Real.norm_of_nonneg (mag_nonneg _ _)]
  exact (velocity_estimate d.form inI (d.left _ inI) (d.right _ inI)).trans
    ((le_abs_self _).trans hx)

theorem Realization.slope (d : Realization δ F n m) (i j) : Rapid (deriv (F i j)) := by
  intro N
  filter_upwards [d.velocity N] with x hx
  exact (entry_le (vel F) x i j).trans ((le_abs_self _).trans hx)

theorem Realization.extension (d : Realization δ F n m) (i j) :
    ContDiffOn ℝ 1 (F i j) (Ioo (-δ) δ) := by
  have off : ContDiffOn ℝ ∞ (F i j) (Ioo (-δ) δ \ {0}) := by
    intro x hx
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx.2) with n | p
    · exact (contDiffAt_const.congr_of_eventuallyEq (d.off i j n)).contDiffWithinAt
    exact (d.form.entry ⟨p, hx.1.2⟩ i j).contDiffWithinAt
  have h : ContDiffOn ℝ (↑(1:ℕ)) (F i j) (Ioo (-δ) δ) := by
    apply extend_order isOpen_Ioo off
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa using d.entry i j
    · simpa using d.slope i j
  simpa using h

theorem Realization.nonzero (d : Realization δ F n m) (hx : x ∈ Ioo 0 δ) :
    ∃ i j, F i j x ≠ 0 := by
  by_contra! e
  have h := d.form.magnitude hx
  have p := height_pos hx.1
  simp [mag, energy, e] at h
  exact p.ne h

end Submersion.Factorization.Obstruction
