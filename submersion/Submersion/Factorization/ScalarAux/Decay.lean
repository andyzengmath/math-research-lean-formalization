module

public import Submersion.Factorization.ScalarAux.Zoom

/-!
# Uniform control of the rescaled errors

Differentiating a transported remainder either differentiates a
smooth coefficient or lowers the order of the remainder and the
power of the radius together.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {R : ℝ → ℂ} {g : ℝ → ℝ} {A : Point → ℂ} {m j : ℕ} {z s : ℝ} {y : ℂ}

def puncture : Set Point := {q | q.1 ≠ 0}

theorem moving_limit (u : ContDiff ℝ m R) (v : Vanishes m z R) (h : ContDiff ℝ ∞ g)
    (sa : ∀ᶠ q in 𝓝 (0, y, s), ContDiffAt ℝ ∞ A q) (hj : j ≤ m) :
    Tendsto (fun q : Point ↦ iteratedDeriv j (moving z m R g A q.1 q.2.1) q.2.2)
      (𝓝[puncture] (0, y, s)) (𝓝 0) := by
  induction j generalizing A R m with
  | zero =>
    have e := sa.self_of_nhds.continuousAt.tendsto.mul (scaled_limit v h s y)
    rw [mul_zero] at e
    simp only [iteratedDeriv_zero]
    exact e.mono_left nhdsWithin_le_nhds
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      have d : ContDiff ℝ m (deriv R) := ContDiff.deriv' (by simpa using u)
      have t := ih u v (sa.mono fun _ a ↦ along_regular a) (by omega)
      have r := ih d (v.derivative u) (sa.mono fun _ a ↦ weighted_regular a h) (by omega)
      have b := t.add r
      rw [add_zero] at b
      apply b.congr'
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_eventually_nhds.mpr sa)] with q ne a
      have ca := moving_regular (z := z) u h (along_regular a.self_of_nhds)
      have cw := moving_regular (z := z) d h (weighted_regular a.self_of_nhds h)
      have eq : deriv (moving z (m+1) R g A q.1 q.2.1) =ᶠ[𝓝 q.2.2]
          moving z (m+1) R g (along A) q.1 q.2.1 +
          moving z m (deriv R) g (weighted g A) q.1 q.2.1 := by
        have c : Continuous (fun t : ℝ ↦ (q.1, q.2.1, t)) := by fun_prop
        filter_upwards [(c.tendsto q.2.2).eventually a] with t ht
        exact moving_derivative u h ht ne
      rw [iteratedDeriv_succ', eq.iteratedDeriv_eq,
        iteratedDeriv_add (ca.of_le (by exact_mod_cast (by omega : j ≤ m+1)))
          (cw.of_le (by exact_mod_cast (by omega : j ≤ m)))]

theorem uniform_tube {X : Type} [TopologicalSpace X] {K : Set X} (c : IsCompact K)
    {P : ℝ × X → Prop} (h : ∀ x ∈ K, ∀ᶠ q in 𝓝 ((0 : ℝ), x), P q) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, P (r, x) := by
  have sub : {(0 : ℝ)} ×ˢ K ⊆ interior {q | P q} := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    rw [show r = 0 from hr, mem_interior_iff_mem_nhds]
    exact h x hx
  obtain ⟨U, V, o, _, hu, hv, w⟩ := generalized_tube_lemma
    isCompact_singleton c isOpen_interior sub
  filter_upwards [o.mem_nhds (hu (mem_singleton _))] with r hr
  exact fun x hx ↦ interior_subset (w ⟨hr, hv hx⟩)

theorem moving_uniform (u : ContDiff ℝ m R) (v : Vanishes m z R) (h : ContDiff ℝ ∞ g)
    {K : Set (ℂ × ℝ)} (c : IsCompact K)
    (a : ∀ t ∈ K, ∀ᶠ q in 𝓝 (0,t), ContDiffAt ℝ ∞ A q)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → ∀ t ∈ K, ∀ i ≤ m,
      ‖iteratedDeriv i (moving z m R g A r t.1) t.2‖ < ε := by
  have b (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ K, r ≠ 0 →
        ‖iteratedDeriv j (moving z m R g A r t.1) t.2‖ < ε := by
    refine uniform_tube (P := fun q ↦ q.1 ≠ 0 →
      ‖iteratedDeriv j (moving z m R g A q.1 q.2.1) q.2.2‖ < ε) c ?_
    rintro ⟨y,s⟩ ht
    have e := moving_limit u v h (a _ ht) (Finset.mem_range_succ_iff.mp hj)
    exact eventually_nhdsWithin_iff.mp (e.norm.eventually (gt_mem_nhds (by simpa using pe)))
  filter_upwards [(eventually_all_finset _).mpr b] with r hr ne
  exact fun t ht i hi ↦ hr i (Finset.mem_range_succ_iff.mpr hi) t ht ne

end Submersion.Factorization.ScalarAux
