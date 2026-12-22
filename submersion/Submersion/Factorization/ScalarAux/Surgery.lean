module

public import Submersion.Factorization.ScalarAux.Side

/-!
# Smoothing at all zeros in a compact set

Each modification is exact in norm and agrees with the previous
curve near the other zeros. The final convolution is therefore only
needed away from the zero set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {u v w : ℝ → ℂ} {K U : Set ℝ} {z ε : ℝ} {m : ℕ}

theorem modify (sv : ContDiff ℝ m v) (s : ContDiff ℝ ∞ (mass v))
    (c : HasCompactSupport (mass v)) (nz : ¬ FlatAt (mass v) z)
    (mem : U ∈ 𝓝 z) (p : 0 < ε) :
    ∃ w, (∀ x, Close m ε v w x) ∧ (∀ x ∉ U, w =ᶠ[𝓝 x] v) ∧
      ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ w x := by
  obtain ⟨l, b, a⟩ := profile s c nz
  obtain ⟨H, h⟩ := matching sv a
  have e := radii sv h mem p
  have neg : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have punctured : ∀ᶠ r in 𝓝[≠] (0:ℝ), r ≠ 0 := self_mem_nhdsWithin
  obtain ⟨r, pr, ar, br⟩ := (punctured.and
    (eventually_nhdsWithin_of_eventually_nhds (e.and (neg.eventually e)))).exists
  have A := ar pr
  have B := br (neg_ne_zero.mpr pr)
  obtain ⟨y, hy, ey⟩ := A.endpoint
  obtain ⟨t, ht, et⟩ := B.endpoint
  let f := side v H z l m r y
  let g := side v H z l m (-r) t
  let w := f + g - model z l H
  have central : w =ᶠ[𝓝 z] model z l H := by
    filter_upwards [A.central (x := z) y (by norm_num),
      B.central (x := z) t (by norm_num)] with x a b
    simp [w, f, g, a, b]
  have close (x : ℝ) : Close m ε v w x ∧ (x ∉ U → w =ᶠ[𝓝 x] v) := by
    rcases le_total 0 ((x-z)/r) with pos | nonpos
    · obtain ⟨d, o⟩ := A.side_ok sv h hy ey p pos
      have eq : w =ᶠ[𝓝 x] f := by
        filter_upwards [B.central (x := x) t (by rw [div_neg]; linarith)] with x hx
        simp [w, g, hx]
      exact ⟨d.copy eq, fun hx ↦ eq.trans (o hx)⟩
    · have q : 0 ≤ (x-z)/(-r) := by rw [div_neg]; linarith
      obtain ⟨d, o⟩ := B.side_ok sv h ht et p q
      have eq : w =ᶠ[𝓝 x] g := by
        filter_upwards [A.central (x := x) y (by linarith)] with x hx
        simp [w, f, hx]
      exact ⟨d.copy eq, fun hx ↦ eq.trans (o hx)⟩
  exact ⟨w, fun x ↦ (close x).1, fun x ↦ (close x).2, central.eventuallyEq_nhds.mono
    fun _ eq ↦ (smooth_model h.smooth).contDiffAt.congr_of_eventuallyEq eq⟩

theorem Close.trans (a : Close m (ε/2) v u z) (b : Close m (ε/2) u w z) :
    Close m ε v w z := by
  refine ⟨b.reg, b.size.trans a.size, fun i hi ↦ ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (iteratedDeriv i u z) _).trans_lt
  linarith only [b.error i hi, a.error i hi]

theorem isolated_zeros (s : ContDiff ℝ ∞ (mass v)) (c : HasCompactSupport (mass v))
    (k : IsCompact K) (off : ∀ z ∈ K, ¬ FlatAt (mass v) z) :
    (K ∩ {x | mass v x = 0}).Finite := by
  apply (k.inter_right (isClosed_eq s.continuous continuous_const)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro z ⟨hz, zero⟩
  obtain ⟨l, b, a⟩ := profile s c (off _ hz)
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp a.isolated
  refine ⟨U, op, Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem, hz, zero⟩)⟩
  exact fun t ht ↦ by_contra fun ne ↦ sub ht.1 ne ht.2.2

theorem surgery (sv : ContDiff ℝ m v) (s : ContDiff ℝ ∞ (mass v))
    (c : HasCompactSupport (mass v)) {S : Set ℝ} (finite : S.Finite)
    (off : ∀ z ∈ S, ¬ FlatAt (mass v) z) (p : 0 < ε) :
    ∃ w, (∀ x, Close m ε v w x) ∧ ∀ z ∈ S, ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ w x := by
  induction S, finite using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨v, Close.same sv p, by simp⟩
  | @insert z S hz finite ih =>
    obtain ⟨u, cu, sm⟩ := ih (fun x hx ↦ off x (mem_insert_of_mem _ hx)) (half_pos p)
    have eq : mass u = mass v := funext fun t ↦ congrArg (· ^ 2) (cu t).size
    have su : ContDiff ℝ m u := contDiff_iff_contDiffAt.mpr (fun x ↦ (cu x).reg)
    obtain ⟨w, cw, same, atz⟩ := modify su (by rwa [eq]) (by rwa [eq])
      (by rw [eq]; exact off _ (mem_insert z S))
      (finite.isClosed.isOpen_compl.mem_nhds hz) (half_pos p)
    refine ⟨w, fun x ↦ (cu x).trans (cw x), ?_⟩
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact atz
    filter_upwards [sm t ht, (same t (notMem_compl_iff.mpr ht)).eventuallyEq_nhds] with x a b
    exact a.congr_of_eventuallyEq b

end Submersion.Factorization.ScalarAux
