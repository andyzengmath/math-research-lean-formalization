module

public import Submersion.Factorization.Bony.Glue

/-!
# Extending the finite-order pair by zero

Two spare powers of the gauge give a zero derivative at every
inactive point. Induction applies to the derivative of the same
extension, also at accumulation points.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Assembly Interval.Windows Asymptotics

variable {σ f : ℝ → ℝ} {n s : ℕ} {B z : ℝ} {F : ℝ → ℂ}

theorem off_deriv (g : Gauge σ) (b : 0 ≤ B)
    (zero : ∀ t ∈ large, σ t = 0 → F t = 0)
    (bound : ∀ t ∈ active σ, Control n (n+2) B (σ t) F t)
    (hz : z ∈ large) (off : σ z = 0) : HasDerivAt F 0 z := by
  have add : Tendsto (fun t ↦ z+t) (𝓝 (0:ℝ)) (𝓝 z) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) _).const_add z
  have h : (fun t ↦ F (z+t)) =O[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    apply IsBigO.of_bound B
    filter_upwards [add.eventually (isOpen_Ioo.eventually_mem hz)] with t ht
    rcases (g.nonneg _ ht).eq_or_lt with e | p
    · rw [zero _ ht e.symm, norm_zero]
      positivity
    have near : σ (z+t) ≤ ‖t‖ := by
      have l := g.lip z hz (z+t) ht
      rw [off, dist_comm, dist_eq_norm, add_sub_cancel_left] at l
      linarith
    have d := (pow_le_pow_of_le_one p.le (g.small _ ht) (show 2 ≤ n+2-0 by omega)).trans
      (pow_le_pow_left₀ p.le near 2)
    have val := (bound _ ⟨ht, p⟩ 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left d b)
    simpa only [iteratedDeriv_zero, norm_pow] using val
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero z hz off, sub_zero, smul_zero] using
    h.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

theorem regular (g : Gauge σ) (b : 0 ≤ B)
    (smooth : ∀ t ∈ active σ, ContDiffAt ℝ ∞ F t)
    (zero : ∀ t ∈ large, σ t = 0 → F t = 0)
    (bound : ∀ t ∈ active σ, Control n (n+2) B (σ t) F t) :
    ContDiffOn ℝ n F large := by
  induction n generalizing F
  all_goals
    have d (z) := off_deriv (z := z) g b zero bound
    have dif : DifferentiableOn ℝ F large := by
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      rcases (g.nonneg _ ht).eq_or_lt with e | p
      · exact (d t ht e.symm).differentiableAt
      · exact (smooth t ⟨ht, p⟩).differentiableAt (by simp)
  case zero => simpa using dif.continuousOn
  case succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen (show IsOpen large from isOpen_Ioo)]
    refine ⟨dif, by simp, ih (F := deriv F) (fun t ht ↦ (smooth t ht).derivWithin (by simp))
      (fun t ht h ↦ (d t ht h).deriv) ?_⟩
    intro t ht i hi
    rw [← iteratedDeriv_succ']
    simpa only [show n+1+2-(i+1) = n+2-i by omega] using bound t ht (i+1) (by omega)

theorem narrow_large : Icc (-1:ℝ) 1 ⊆ large :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

theorem extend (h : Input f s) (g : Gauge σ) (b : 0 ≤ B)
    (off : ∀ x ∈ large, σ x = 0 → f x = 0)
    (good : ∀ t ∈ active σ, LiftAt f n (n+2) B (σ t) F t) :
    ∃ u : ℝ → ℂ, ContDiff ℝ n u ∧ ∀ x, ‖u x‖^2 = f x := by
  classical
  let u := (active σ).indicator F
  have local_eq (x) (hx : x ∈ active σ) : u =ᶠ[𝓝 x] F :=
    (g.op.eventually_mem hx).mono fun _ ht ↦ indicator_of_mem ht F
  have sol (x) (hx : x ∈ active σ) := (good x hx).congr (local_eq _ hx)
  have inactive (t) (ht : t ∈ large) (ne : t ∉ active σ) : σ t = 0 :=
    le_antisymm (le_of_not_gt (fun p ↦ ne ⟨ht, p⟩)) (g.nonneg _ ht)
  have zero (t) (_ : t ∈ large) (z : σ t = 0) : u t = 0 :=
    indicator_of_notMem (show t ∉ active σ from fun e ↦ e.2.ne' z) _
  have reg := regular g b (fun _ hx ↦ (sol _ hx).smooth) zero (fun _ hx ↦ (sol _ hx).jets)
  have square (x) : ‖u x‖^2 = f x := by
    by_cases ht : x ∈ active σ
    · exact (sol _ ht).square
    have fx : f x = 0 := by
      by_contra ne
      have hl := narrow_large (h.narrow x ne)
      exact ne (off _ hl (inactive _ hl ht))
    simp [u, ht, fx]
  refine ⟨u, contDiff_iff_contDiffAt.mpr ?_, square⟩
  intro x
  by_cases hx : x ∈ large
  · exact reg.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have outside : x ∈ (Icc (-1:ℝ) 1)ᶜ := fun m ↦ hx (narrow_large m)
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem outside] with t ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((square t).trans (not_not.mp (mt (h.narrow t) ht))))

end Submersion.Factorization.Bony
