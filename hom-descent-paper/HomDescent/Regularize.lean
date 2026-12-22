module

public import HomDescent.Tower
public import Mathlib.Tactic.Abel

/-!
# Regularized steps in a Banach tower

Section 4 of the paper. Smoothing need not commute with the differential. Only
the error after losing one level has to become small.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace HomDescent.Tower

variable (T : Tower)

/-- A nontrivial parameter filter allows, in particular, positive parameters tending to zero. -/
structure Smoothing where
  Param : Type
  along : Filter Param
  live : along.NeBot
  t : Param → ∀ n, T.X n →L[ℂ] T.X (n + 1)
  degree : ∀ e n, HasDegree (T.C n) (T.C (n + 1)) (t e n) 0
  compat : ∀ e n x, T.ρ (n + 1) (t e (n + 1) x) = t e n (T.ρ n x)
  small : ∀ n, Tendsto (fun e ↦
    ‖T.ρ n - (T.ρ n).comp ((T.ρ (n + 1)).comp (t e (n + 1)))‖) along (𝓝 0)

namespace Lifts

variable {T : Tower} (a : T.Lifts) (t : T.Smoothing)

/-- The error homotopy at level `n`. -/
def z (e : t.Param) (n : ℕ) : T.X n →L[ℂ] T.X n :=
  (a.s n).comp (ContinuousLinearMap.id ℂ _ - (T.ρ n).comp (t.t e n))

/-- Regularize the lift by adding a boundary so it stays a chain map. -/
def step (e : t.Param) (n : ℕ) : T.X n →L[ℂ] T.X (n + 1) :=
  let h := (a.s (n + 1)).comp (t.t e n)
  a.K n + (T.C (n + 1)).d.comp h + h.comp (T.C n).d

theorem z_apply (e : t.Param) (n) (x : T.X n) :
    a.z t e n x = a.s n (x - T.ρ n (t.t e n x)) := rfl

theorem step_apply (e : t.Param) (n) (x : T.X n) :
    a.step t e n x = a.K n x + (T.C (n + 1)).d (a.s (n + 1) (t.t e n x)) +
      a.s (n + 1) (t.t e n ((T.C n).d x)) := rfl

theorem z_degree (e : t.Param) (n) : HasDegree (T.C n) (T.C n) (a.z t e n) (-1) := by
  intro i x hx
  rw [z_apply]
  apply a.s_degree
  apply ((T.C n).grade i).sub_mem hx
  have h := T.down_degree (Nat.le_succ n) _ _ (t.degree e n i x hx)
  simpa only [add_zero] using h

theorem step_degree (e : t.Param) (n) :
    HasDegree (T.C n) (T.C (n + 1)) (a.step t e n) 0 := by
  intro i x hx
  rw [step_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ (a.K_degree n i x hx) ?_) ?_
  · have h := (T.C (n + 1)).d_grade _ _ (a.s_degree (n + 1) _ _ (t.degree e n i x hx))
    simpa using h
  · have h := a.s_degree (n + 1) _ _ (t.degree e n _ _ ((T.C n).d_grade i x hx))
    simpa using h

theorem step_chain (e : t.Param) (n) (x : T.X n) :
    (T.C (n + 1)).d (a.step t e n x) = a.step t e n ((T.C n).d x) := by
  simp only [step_apply, map_add, a.K_chain, Cochain.square, map_zero, add_zero]

theorem z_compat (e : t.Param) (n) (x : T.X (n + 1)) :
    T.ρ n (a.z t e (n + 1) x) = a.z t e n (T.ρ n x) := by
  rw [z_apply, z_apply, a.s_compat, map_sub, t.compat]

theorem step_compat (e : t.Param) (n) (x : T.X (n + 1)) :
    T.ρ (n + 1) (a.step t e (n + 1) x) = a.step t e n (T.ρ n x) := by
  simp only [step_apply, map_add, a.K_compat, ← T.down_chain, a.s_compat, t.compat]

theorem step_homotopy (e : t.Param) (n) (x : T.X n) :
    x - T.ρ n (a.step t e n x) =
      (T.C n).d (a.z t e n x) + a.z t e n ((T.C n).d x) := by
  have h := a.homotopy n x
  simp only [step_apply, z_apply, map_add, map_sub, ← T.down_chain, a.s_compat]
  rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, h]
  abel

/-- The loss of one level allows the error of the next step to be made small
uniformly on the whole input unit ball, after the preceding product is fixed. -/
theorem choose_small {j n : ℕ} (f : T.X j →L[ℂ] T.X (n + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : t.Param, ‖(T.ρ n).comp ((a.z t e (n + 1)).comp f)‖ ≤ δ := by
  have live := t.live
  have h := ((t.small n).const_mul ‖a.s n‖).mul_const ‖f‖
  rw [mul_zero, zero_mul] at h
  obtain ⟨e, he⟩ := (h.eventually (gt_mem_nhds hδ)).exists
  let err := T.ρ n - (T.ρ n).comp ((T.ρ (n + 1)).comp (t.t e (n + 1)))
  have eq : (T.ρ n).comp ((a.z t e (n + 1)).comp f) = ((a.s n).comp err).comp f := by
    ext x
    change T.ρ n (a.z t e (n + 1) (f x)) =
      a.s n (T.ρ n (f x) - T.ρ n (T.ρ (n + 1) (t.t e (n + 1) (f x))))
    rw [z_apply, a.s_compat, map_sub]
  refine ⟨e, ?_⟩
  rw [eq]
  exact (((a.s n).comp err).opNorm_comp_le f).trans
    ((mul_le_mul_of_nonneg_right ((a.s n).opNorm_comp_le err) (norm_nonneg f)).trans he.le)

end Lifts
end HomDescent.Tower
