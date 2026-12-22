module

public import Submersion.Factorization.ScalarAux.Radius

/-!
# The modification preserves the norm exactly
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {v H : ℝ → ℂ} {r ε z s : ℝ} {U : Set ℝ} {m l : ℕ} {y : ℂ}

def patch (v H : ℝ → ℂ) (z : ℝ) (l m : ℕ) (r : ℝ) (y : ℂ) :=
  model z l H + unzoom m z r (scaledError v H z l m r y)

theorem Radius.value (h : Radius v H z l m U ε r) (y : ℂ) (s : ℝ) :
    patch v H z l m r y (z+r*s) = model z l H (z+r*s) +
      coeff z l H (r,y,s) * (v (z + r*freeze s) - model z l H (z + r*freeze s)) := by
  rw [patch, Pi.add_apply, unzoom, add_sub_cancel_left, mul_div_cancel_left₀ _ h.ne,
    scaledError, moving, ← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ h.ne), Pi.sub_apply]

theorem Radius.ratio (h : Radius v H z l m U ε r) (y : ℂ) (p : s ∈ region) :
    coeff z l H (r,y,s) * model z l H (z + r*freeze s) =
      bridge y s * model z l H (z+r*s) := by
  have ne : core z l H r (freeze s) ≠ 0 := core_ne p (h.away _ (freeze_region p).2)
  rw [core_model, core_model, Complex.real_smul, Complex.real_smul]
  unfold coeff
  dsimp only
  field_simp

theorem Radius.outer (h : Radius v H z l m U ε r) (hy : y ∈ arc) (p : s ∈ region)
    (hs : 2 ≤ s) : patch v H z l m r y (z+r*s) = v (z+r*s) := by
  have ne : core z l H r (freeze s) ≠ 0 := core_ne p (h.away _ (freeze_region p).2)
  rw [freeze_outer hs] at ne
  rw [h.value, coeff]
  simp only [freeze_outer hs, mul_inv_cancel₀ ne, bridge_one hy (by linarith : 1 ≤ s),
    one_mul, add_sub_cancel]

theorem Radius.inner (h : Radius v H z l m U ε r) (y : ℂ) (hs : s ≤ 1/2) :
    patch v H z l m r y (z+r*s) = model z l H (z+r*s) := by
  rw [h.value, coeff]
  simp [bridge_zero y hs]

theorem Radius.exact (h : Radius v H z l m U ε r) (hy : y ∈ arc)
    (endpoint : v (z+r) = y^2 * model z l H (z+r)) (p : s ∈ region) :
    ‖patch v H z l m r y (z+r*s)‖ = ‖v (z+r*s)‖ := by
  rw [← h.size _ p, h.value]
  have ratio := h.ratio y p
  rcases le_total s 1 with a | a
  · rw [freeze_inner a, mul_one] at ratio ⊢
    rw [endpoint, ← sub_one_mul, mul_left_comm, ratio, ← mul_assoc,
      ← one_add_mul, mul_comm (y^2-1), norm_mul, bridge_path hy, one_mul]
  · rw [bridge_one hy a, one_mul] at ratio
    rw [mul_sub, ratio, add_sub_cancel, norm_mul, ← h.size _ (freeze_region p).2,
      ← norm_mul, ratio]

end Submersion.Factorization.ScalarAux
