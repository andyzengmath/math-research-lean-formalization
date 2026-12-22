module

public import Submersion.Factorization.Density.Linear

/-!
# Uniform approximation of finitely many derivatives on compact sets

For a jointly finite-order family the partial derivatives in the second
coordinate are jointly continuous. The compact tube lemma gives a common
parameter neighborhood, including at the boundary of the compact set.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Submersion.Factorization.Density

variable {K : Set ℝ} {U : Set (ℝ × ℝ)} {m : ℕ}

theorem tubes (c : IsCompact K) (op : IsOpen U) (inside : ∀ x ∈ K, (0,x) ∈ U) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ K, (e,x) ∈ U := by
  have sub : {(0:ℝ)} ×ˢ K ⊆ U := by
    rintro ⟨e,x⟩ ⟨he,hx⟩
    change e = 0 at he
    subst e
    exact inside x hx
  obtain ⟨S, T, s, _, hs, ht, st⟩ := generalized_tube_lemma isCompact_singleton c op sub
  filter_upwards [s.mem_nhds (hs (mem_singleton _))] with e he
  exact fun x hx ↦ st ⟨he, ht hx⟩

theorem partial_continuous {f : ℝ × ℝ → ℝ} (op : IsOpen U) (s : ContDiffOn ℝ m f U)
    (k : ℕ) (hk : k ≤ m) :
    ContinuousOn (fun z : ℝ × ℝ ↦ iteratedDeriv k (fun t ↦ f (z.1,t)) z.2) U := by
  induction k generalizing f m with
  | zero => simpa using s.continuousOn
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      let d (z : ℝ × ℝ) := deriv (fun t ↦ f (z.1,t)) z.2
      have sd : ContDiffOn ℝ m d U := by
        have diff : ContDiffOn ℝ m (fderiv ℝ f) U := s.fderiv_of_isOpen op (by simp)
        refine (diff.clm_apply (contDiffOn_const (c := ((0,1) : ℝ × ℝ)))).congr ?_
        intro z hz
        have dz := (s.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
        exact (dz.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).hasDerivAt.deriv
      simp_rw [iteratedDeriv_succ']
      exact ih sd (by omega)

theorem close_derivatives {f : ℝ × ℝ → ℝ} {v : ℝ → ℝ} (c : IsCompact K)
    (op : IsOpen U) (inside : ∀ x ∈ K, (0,x) ∈ U) (s : ContDiffOn ℝ m f U)
    (sv : ContDiff ℝ m v) (eq : ∀ x, (0,x) ∈ U → f (0,x) = v x) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ x ∈ K, ∀ k ≤ m,
      ‖iteratedDeriv k (fun t ↦ f (e,t)) x - iteratedDeriv k v x‖ ≤ ε := by
  have near : ∀ᶠ e in 𝓝 (0:ℝ), ∀ k ∈ Finset.range (m+1), ∀ x ∈ K,
      ‖iteratedDeriv k (fun t ↦ f (e,t)) x - iteratedDeriv k v x‖ < ε := by
    apply (eventually_all_finset _).mpr
    intro k hk
    have le := Finset.mem_range_succ_iff.mp hk
    let F (z : ℝ × ℝ) :=
      ‖iteratedDeriv k (fun t ↦ f (z.1,t)) z.2 - iteratedDeriv k v z.2‖
    have cf : ContinuousOn F U := ((partial_continuous op s k le).sub
      (((sv.continuous_iteratedDeriv k (by exact_mod_cast le)).comp continuous_snd).continuousOn)
      ).norm
    have o : IsOpen {z ∈ U | F z < ε} := by
      apply isOpen_iff_mem_nhds.mpr
      rintro z ⟨hz, h⟩
      exact inter_mem (op.mem_nhds hz)
        ((cf.continuousAt (op.mem_nhds hz)).eventually (gt_mem_nhds h))
    have mem (x) (hx : x ∈ K) : (0,x) ∈ {z ∈ U | F z < ε} := by
      have h : (fun t ↦ f (0,t)) =ᶠ[𝓝 x] v := by
        have cont : Continuous (fun t : ℝ ↦ ((0:ℝ),t)) := continuous_const.prodMk continuous_id
        filter_upwards [cont.continuousAt.eventually (op.eventually_mem (inside x hx))]
          with t ht
        exact eq t ht
      refine ⟨inside x hx, ?_⟩
      change ‖iteratedDeriv k (fun t ↦ f (0,t)) x - iteratedDeriv k v x‖ < ε
      rwa [h.iteratedDeriv_eq, sub_self, norm_zero]
    exact (tubes c o mem).mono fun _ h x hx ↦ (h x hx).2
  exact near.mono fun _ h x hx k hk ↦ (h k (Finset.mem_range_succ_iff.mpr hk) x hx).le

end Submersion.Factorization.Density
