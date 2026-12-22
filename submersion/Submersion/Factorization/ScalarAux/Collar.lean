module

public import Submersion.Factorization.ScalarAux.Smoothing
public import Submersion.Factorization.ScalarAux.Surgery

/-!
# Uniform approximation on a compact collar

The joint smoothing parameter gives continuity of the spatial jets.
Each nonzero parameter gives a smooth slice on a neighborhood of
the compact set if the parameter is sufficiently small.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {m : ℕ} {v : ℝ → ℂ} {K : Set ℝ} {ε : ℝ}

theorem partial_jet {F : ℝ → ℝ → ℂ} {q : ℝ × ℝ}
    (s : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ F p.1 p.2) q) (j : ℕ) (hj : j ≤ m) :
    ContinuousAt (fun p : ℝ × ℝ ↦ iteratedDeriv j (F p.1) p.2) q := by
  induction j generalizing F m with
  | zero => simpa using s.continuousAt
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp_rw [iteratedDeriv_succ']
      refine ih (F := fun e ↦ deriv (F e)) (m := m) ?_ (by omega)
      have a : ContDiffAt ℝ m (fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2)) q :=
        s.fderiv_right (by simp)
      apply (a.clm_apply (contDiffAt_const (c := (0,1)))).congr_of_eventuallyEq
      have d : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2) q :=
        s.of_le (by exact_mod_cast Nat.succ_pos m)
      filter_upwards [d.eventually (by simp)] with p hp
      exact ((hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

theorem smooth_parameter (c : IsCompact K) (s : ContDiff ℝ m v) (d : ContDiff ℝ ∞ (mass v))
    (fixed : ∀ z ∈ K, mass v z = 0 → ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ v x) (pe : 0 < ε) :
    ∃ w, (∀ x, ‖w x‖ = ‖v x‖) ∧ (∀ z ∈ K, ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ w x) ∧
      ∀ z ∈ K, Close m ε v w z := by
  let S := K ∩ {x | mass v x = 0}
  let U := interior {x | ContDiffAt ℝ ∞ v x}
  have inc : S ⊆ U := fun _ hx ↦ mem_interior_iff_mem_nhds.mpr (fixed _ hx.1 hx.2)
  obtain ⟨φ, a⟩ := cutoff (c.inter_right (isClosed_eq d.continuous continuous_const))
    isOpen_interior inc
  have b := a.mul (u := v) le_rfl (fun _ hx ↦ interior_subset hx)
  let F := restore v φ
  have center (z) (hz : z ∈ K) :
      ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ F q.1 q.2) (0,z) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0,z), q.1 ≠ 0 → ContDiffAt ℝ ∞ (F q.1) q.2 := by
    by_cases zero : mass v z = 0
    · have o := a.one z ⟨hz, zero⟩
      constructor
      · apply (s.comp (contDiff_snd (E := ℝ))).contDiffAt.congr_of_eventuallyEq
        filter_upwards [(continuous_snd.tendsto ((0:ℝ),z)).eventually o] with q h
        exact restore_one v q.1 h
      · filter_upwards [(continuous_snd.tendsto ((0:ℝ),z)).eventually
          (o.eventuallyEq_nhds.and (fixed _ hz zero))] with q h _
        exact h.2.congr_of_eventuallyEq (h.1.mono fun _ ht ↦ restore_one v _ ht)
    have ne : v z ≠ 0 := fun eq ↦ zero (by simp [mass, eq])
    have nz : blend v φ 0 z ≠ 0 := by rwa [blend_zero]
    have j := blend_joint s a.smooth
    refine ⟨project_regular (a := fun p : ℝ × ℝ ↦ v p.2)
      ((s.comp contDiff_snd).contDiffAt.norm ℝ ne) j.contDiffAt nz, ?_⟩
    filter_upwards [(j.continuous.tendsto (0,z)).eventually (eventually_ne_nhds nz),
      (continuous_snd.tendsto ((0:ℝ),z)).eventually
        (d.continuous.continuousAt.eventually_ne zero)] with q hq md e
    have norm : ContDiffAt ℝ ∞ (fun t ↦ ‖v t‖) q.2 := by
      simpa [mass, Real.sqrt_sq] using d.contDiffAt.sqrt md
    exact project_regular norm (blend_smooth s.continuous a.smooth b e).contDiffAt hq
  have slice (z) (hz : z ∈ K) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,z),
      q.1 ≠ 0 → ∀ᶠ x in 𝓝 q.2, ContDiffAt ℝ ∞ (F q.1) x := by
    filter_upwards [eventually_eventually_nhds.mpr (center z hz).2] with q hq ne
    have c : Continuous (fun t : ℝ ↦ (q.1, t)) := by fun_prop
    exact ((c.tendsto q.2).eventually hq).mono fun _ h ↦ h ne
  have near (z) (hz : z ∈ K) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,z), ∀ i ≤ m,
      ‖iteratedDeriv i (F q.1) q.2 - iteratedDeriv i v q.2‖ < ε := by
    simp only [← Finset.mem_range_succ_iff]
    apply (eventually_all_finset _).mpr
    intro i hi
    have le := Finset.mem_range_succ_iff.mp hi
    have cj := partial_jet (F := F) (center z hz).1 i le
    have ct := (s.continuous_iteratedDeriv i (by exact_mod_cast le)).comp
      (continuous_snd (X := ℝ))
    exact (cj.sub ct.continuousAt).norm.eventually
      (gt_mem_nhds (by simpa [F, restore_zero] using pe))
  have good := uniform_tube (P := fun q ↦ (q.1 ≠ 0 → ∀ᶠ x in 𝓝 q.2,
      ContDiffAt ℝ ∞ (F q.1) x) ∧ ∀ i ≤ m,
      ‖iteratedDeriv i (F q.1) q.2 - iteratedDeriv i v q.2‖ < ε)
    c (fun z hz ↦ (slice z hz).and (near z hz))
  have punctured : ∀ᶠ e in 𝓝[≠] (0:ℝ), e ≠ 0 := self_mem_nhdsWithin
  obtain ⟨e, ne, g⟩ := (punctured.and (eventually_nhdsWithin_of_eventually_nhds good)).exists
  have sm (z) (hz : z ∈ K) := (g z hz).1 ne
  exact ⟨F e, fun _ ↦ project_norm _ _, sm, fun z hz ↦
    ⟨(sm z hz).self_of_nhds.of_le (by simp), project_norm _ _, (g z hz).2⟩⟩

end Submersion.Factorization.ScalarAux
