module

public import Submersion.Factorization.ScalarAux.Identity

/-!
# Joining the local and original curves on one side
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {v H w u : ℝ → ℂ} {r ε z x : ℝ} {U : Set ℝ} {m l : ℕ} {y : ℂ}

structure Close (m : ℕ) (ε : ℝ) (v w : ℝ → ℂ) (x : ℝ) : Prop where
  reg : ContDiffAt ℝ m w x
  size : ‖w x‖ = ‖v x‖
  error : ∀ i ≤ m, ‖iteratedDeriv i w x - iteratedDeriv i v x‖ < ε

theorem Close.copy (b : Close m ε v w x) (e : u =ᶠ[𝓝 x] w) : Close m ε v u x :=
  ⟨b.reg.congr_of_eventuallyEq e, by rw [e.eq_of_nhds, b.size],
    fun i hi ↦ by rw [e.iteratedDeriv_eq]; exact b.error i hi⟩

theorem Close.same (sv : ContDiff ℝ m v) (p : 0 < ε) (x : ℝ) : Close m ε v v x :=
  ⟨sv.contDiffAt, rfl, fun _ _ ↦ by simpa using p⟩

theorem Radius.close (a : Radius v H z l m U ε r) (sv : ContDiff ℝ m v)
    (h : Match v z l m H) (hy : y ∈ arc)
    (e : v (z+r) = y^2 * model z l H (z+r)) (p : (x-z)/r ∈ region) :
    Close m ε v (patch v H z l m r y) x := by
  have pt : z+r*((x-z)/r) = x := by rw [mul_div_cancel₀ _ a.ne, add_sub_cancel]
  have d : ContDiff ℝ m (model z l H) := (smooth_model h.smooth).of_le (by simp)
  have b := coeff_smooth (q := (r,y,(x-z)/r)) (l := l) h.smooth
    (core_ne p (a.away _ (freeze_region p).2)) (segment_ne hy _)
  have reg : ContDiffAt ℝ m (scaledError v H z l m r y) ((x-z)/r) :=
    moving_regular (sv.sub d) freeze_smooth b
  have su := unzoom_regular reg
  refine ⟨d.contDiffAt.add su, ?_, ?_⟩
  · simpa only [pt] using a.exact hy e p
  intro i hi
  have le : (i : WithTop ℕ∞) ≤ m := by exact_mod_cast hi
  have source := a.source _ p i hi
  rw [pt, iteratedDeriv_sub (sv.contDiffAt.of_le le) (d.contDiffAt.of_le le),
    norm_sub_rev] at source
  have target := (unzoom_estimate reg a.ne a.small hi).trans_lt (a.target y hy _ p i hi)
  rw [patch, iteratedDeriv_add (d.contDiffAt.of_le le) (su.of_le le)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (iteratedDeriv i (model z l H) x) _).trans_lt
  rw [add_sub_cancel_left]
  linarith only [source, target]

def side (v H : ℝ → ℂ) (z : ℝ) (l m : ℕ) (r : ℝ) (y : ℂ) (x : ℝ) :=
  if (x-z)/r < 5/2 then patch v H z l m r y x else v x

theorem Radius.central (a : Radius v H z l m U ε r) (y : ℂ)
    (p : (x-z)/r < 1/2) : side v H z l m r y =ᶠ[𝓝 x] model z l H := by
  have c : Continuous (fun t : ℝ ↦ (t-z)/r) := by fun_prop
  filter_upwards [(c.tendsto x).eventually (gt_mem_nhds p)] with t ht
  rw [side, ite_eq_left (ht.trans (by norm_num : (1:ℝ)/2 < 5/2))]
  simpa only [mul_div_cancel₀ _ a.ne, add_sub_cancel] using a.inner y ht.le

theorem Radius.outside (a : Radius v H z l m U ε r) (hy : y ∈ arc)
    (p : 2 < (x-z)/r) : side v H z l m r y =ᶠ[𝓝 x] v := by
  have c : Continuous (fun t : ℝ ↦ (t-z)/r) := by fun_prop
  filter_upwards [(c.tendsto x).eventually (lt_mem_nhds p)] with t ht
  unfold side
  split
  · next hs =>
    have reg : (t-z)/r ∈ region := ⟨lt_trans (by norm_num) ht |>.le, hs.le.trans (by norm_num)⟩
    simpa only [mul_div_cancel₀ _ a.ne, add_sub_cancel] using a.outer hy reg ht.le
  · rfl

theorem Radius.side_ok (a : Radius v H z l m U ε r) (sv : ContDiff ℝ m v)
    (h : Match v z l m H) (hy : y ∈ arc)
    (e : v (z+r) = y^2 * model z l H (z+r)) (pe : 0 < ε) (p : 0 ≤ (x-z)/r) :
    Close m ε v (side v H z l m r y) x ∧
      (x ∉ U → side v H z l m r y =ᶠ[𝓝 x] v) := by
  rcases lt_or_ge 2 ((x-z)/r) with out | small
  · exact ⟨(Close.same sv pe _).copy (a.outside hy out), fun _ ↦ a.outside hy out⟩
  have q : (x-z)/r ∈ region := ⟨p, small.trans (by norm_num)⟩
  have inside : x ∈ U := by
    simpa only [mul_div_cancel₀ _ a.ne, add_sub_cancel] using a.inside _ q
  refine ⟨(a.close sv h hy e q).copy ?_, fun he ↦ (he inside).elim⟩
  have c : Continuous (fun t : ℝ ↦ (t-z)/r) := by fun_prop
  filter_upwards [(c.tendsto x).eventually (gt_mem_nhds
    (small.trans_lt (by norm_num : (2 : ℝ) < 5/2)))] with t ht
  exact ite_eq_left ht

end Submersion.Factorization.ScalarAux
