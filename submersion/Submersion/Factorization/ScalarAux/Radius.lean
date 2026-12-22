module

public import Submersion.Factorization.ScalarAux.Transport
public import Submersion.Factorization.ScalarAux.Scale

/-!
# Admissible radii for a matched local factor

Choose the radius before the direction of rotation. The two halves
of the curve can therefore use a common absolute radius.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {v H : ℝ → ℂ} {r ε z s : ℝ} {U : Set ℝ} {m l : ℕ}

def scaledError (v H : ℝ → ℂ) (z : ℝ) (l m : ℕ) :=
  moving z m (v - model z l H) freeze (coeff z l H)

structure Radius (v H : ℝ → ℂ) (z : ℝ) (l m : ℕ) (U : Set ℝ) (ε r : ℝ) : Prop where
  ne : r ≠ 0
  small : ‖r‖ ≤ 1
  inside : ∀ s ∈ region, z + r*s ∈ U
  away : ∀ s ∈ region, H (z + r*s) ≠ 0
  size : ∀ s ∈ region, ‖model z l H (z + r*s)‖ = ‖v (z + r*s)‖
  source : ∀ s ∈ region, ∀ i ≤ m, ‖iteratedDeriv i (v - model z l H) (z + r*s)‖ < ε/2
  target : ∀ y ∈ arc, ∀ s ∈ region, ∀ i ≤ m, ‖iteratedDeriv i (scaledError v H z l m r y) s‖ < ε/2

theorem radii (u : ContDiff ℝ m v) (h : Match v z l m H) (mem : U ∈ 𝓝 z) (p : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → Radius v H z l m U ε r := by
  have c : IsCompact region := isCompact_Icc
  have d : ContDiff ℝ m (v - model z l H) :=
    u.sub ((smooth_model h.smooth).of_le (by simp))
  have b : ∀ᶠ t in 𝓝 z, ∀ j ∈ Finset.range (m+1),
      ‖iteratedDeriv j (v - model z l H) t‖ < ε/2 := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have le := Finset.mem_range_succ_iff.mp hi
    have zero := Vanishes.jets h.small d i le
    exact (d.continuous_iteratedDeriv i (by exact_mod_cast le)).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa [zero] using half_pos p))
  let P (t : ℝ) := t ∈ U ∧ H t ≠ 0 ∧ ‖model z l H t‖ = ‖v t‖ ∧
    ∀ j ∈ Finset.range (m+1), ‖iteratedDeriv j (v - model z l H) t‖ < ε/2
  have a : ∀ᶠ t in 𝓝 z, P t :=
    (eventually_mem_set.mpr mem).and ((h.smooth.continuous.continuousAt.eventually_ne
      h.ne).and (h.size.and b))
  have on : ∀ᶠ r in 𝓝 (0:ℝ), ∀ s ∈ region, P (z + r*s) := by
    apply uniform_tube (P := fun q ↦ P (z + q.1*q.2)) c
    intro t _
    have w : Continuous (fun q : ℝ × ℝ ↦ z + q.1*q.2) := by fun_prop
    exact (w.tendsto (0,t)).eventually (by simpa using a)
  have e := moving_uniform (A := coeff z l H) d h.small freeze_smooth (arc_compact.prod c)
    (fun _ hx ↦ coeff_near h.smooth h.ne l hx.1 hx.2) (half_pos p)
  filter_upwards [on, e, continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))] with r hr er le ne
  exact ⟨ne, le.le, fun t ht ↦ (hr t ht).1, fun t ht ↦ (hr t ht).2.1,
    fun t ht ↦ (hr t ht).2.2.1,
    fun t ht i hi ↦ (hr t ht).2.2.2 i (Finset.mem_range_succ_iff.mpr hi),
    fun y hy s hs ↦ er ne (y,s) ⟨hy,hs⟩⟩

theorem Radius.endpoint (h : Radius v H z l m U ε r) :
    ∃ y ∈ arc, v (z+r) = y^2 * model z l H (z+r) := by
  have one : (1 : ℝ) ∈ region := by norm_num [region]
  apply arc_root
  · simpa using (h.size _ one).symm
  · unfold model
    rw [add_sub_cancel_left]
    exact smul_ne_zero (pow_ne_zero _ h.ne) (by simpa using h.away 1 one)

end Submersion.Factorization.ScalarAux
