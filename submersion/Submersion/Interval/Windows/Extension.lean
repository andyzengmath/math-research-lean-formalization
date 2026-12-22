module

public import Submersion.Interval.Windows.Fill

/-!
# Extension across the entire flat set

The value and every retained derivative are bounded by a fixed
constant times squared distance to each flat point. Induction
identifies the derivatives of the extension through order j.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Factorization Asymptotics

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {d j n : ℕ}
  {X : ℝ → Rows H d} {K z : ℝ} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {f : ℝ → V}

theorem vanish_deriv (k : 0 ≤ K) (zero : ∀ t ∈ large, FlatAt X t → f t = 0)
    (decay : ∀ t ∈ live X, Decay X j K f t) (hz : z ∈ large) (flat : FlatAt X z) :
    HasDerivAt f 0 z := by
  have add : Tendsto (fun t ↦ z+t) (𝓝 (0:ℝ)) (𝓝 z) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) _).const_add z
  have b : (fun t ↦ f (z+t)) =O[𝓝 (0:ℝ)] (fun t ↦ t^2) := by
    apply IsBigO.of_bound K
    filter_upwards [add.eventually (isOpen_Ioo.eventually_mem hz)] with t ht
    by_cases h : FlatAt X (z+t)
    · rw [zero _ ht h, norm_zero]
      positivity
    have e := (decay _ ⟨ht, h⟩ 0 (Nat.zero_le _)).2 z hz flat
    simpa only [iteratedDeriv_zero, dist_eq_norm, add_sub_cancel_left, norm_pow] using e
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero z hz flat, sub_zero, smul_zero] using
    b.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

theorem regular (k : 0 ≤ K) (smooth : ∀ t ∈ live X, ContDiffAt ℝ ∞ f t)
    (zero : ∀ t ∈ large, FlatAt X t → f t = 0)
    (decay : ∀ t ∈ live X, Decay X j K f t) :
    ContDiffOn ℝ j f large ∧
      ∀ z ∈ large, FlatAt X z → ∀ i ≤ j, iteratedDeriv i f z = 0 := by
  induction j generalizing f
  all_goals
    have dh (z) := vanish_deriv (z := z) k zero decay
    have dif : DifferentiableOn ℝ f large := by
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      by_cases h : FlatAt X t
      · exact (dh t ht h).differentiableAt
      · exact (smooth t ⟨ht, h⟩).differentiableAt (by simp)
  case zero =>
    refine ⟨by simpa using dif.continuousOn, fun t ht h i hi ↦ ?_⟩
    simpa [show i = 0 by omega] using zero t ht h
  case succ j ih =>
    have bound (t) (ht : t ∈ live X) : Decay X j K (deriv f) t := by
      intro i hi
      rw [← iteratedDeriv_succ']
      exact decay t ht _ (Nat.succ_le_succ hi)
    obtain ⟨s, v⟩ := ih (f := deriv f) (fun t ht ↦ (smooth t ht).derivWithin (by simp))
      (fun t ht h ↦ (dh t ht h).deriv) bound
    constructor
    · rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen (show IsOpen large from isOpen_Ioo)]
      exact ⟨dif, by simp, s⟩
    · rintro t ht h (_ | i) hi
      · simpa using zero t ht h
      · rw [iteratedDeriv_succ']
        exact v t ht h i (Nat.le_of_succ_le_succ hi)

theorem extend (sm : ContDiffOn ℝ ∞ X inputDomain) (k : 0 ≤ K)
    {G : ℝ → Pair H d n} (u : ∀ t ∈ live X, Good X G t ∧ Decay X j K G t) :
    ∃ F : ℝ → Pair H d n, Member X j F ∧ JetBound norm F middle j K := by
  classical
  let F := (live X).indicator G
  have eq (t) (ht : t ∈ live X) : F =ᶠ[𝓝 t] G :=
    ((live_open sm).eventually_mem ht).mono fun _ h ↦ indicator_of_mem h G
  have s (t) (ht : t ∈ live X) := (u t ht).1.congr (eq t ht)
  have zero (t) (_ : t ∈ large) (h : FlatAt X t) : F t = 0 :=
    indicator_of_notMem (show t ∉ live X from fun e ↦ e.2 h) _
  have decay (t) (ht : t ∈ live X) : Decay X j K F t := by
    intro i hi
    rw [(eq t ht).iteratedDeriv_eq]
    exact (u t ht).2 i hi
  obtain ⟨reg, flat⟩ := regular k (fun _ ht ↦ (s _ ht).smooth) zero decay
  refine ⟨F, ⟨reg, fun t ht h ↦ (s t ⟨ht, h⟩).smooth, flat, ?_⟩, k, ?_⟩
  · intro t ht
    by_cases h : FlatAt X t
    · have z : X t = 0 := by simpa using h 0
      rw [zero t ht h, z]
      exact represents_zero
    exact (s t ⟨ht, h⟩).rep
  · intro t ht i hi
    by_cases h : FlatAt X t
    · rw [flat t (middle_sub ht) h i hi, norm_zero]
      exact k
    exact (decay t ⟨middle_sub ht, h⟩ i hi).1

end Submersion.Interval.Windows
