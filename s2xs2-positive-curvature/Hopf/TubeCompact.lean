import Hopf.TubeBasic

/-!
# A common radius on a compact base
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

variable {Z V : Type} [TopologicalSpace Z] [NormedAddCommGroup V]

theorem prod_radius {z : Z} {P : Z × V → Prop} (h : ∀ᶠ q in 𝓝 (z, 0), P q) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in 𝓝 z, ∀ w : V, ‖w‖ < r → P (x,w) := by
  rw [nhds_prod_eq] at h
  obtain ⟨s,hs,t,ht,hp⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r,hr,?_⟩
  filter_upwards [hs] with x hx
  intro w hw
  exact hp (show (x,w) ∈ s ×ˢ t from ⟨hx,he (by simpa [Metric.mem_ball] using hw)⟩)

theorem compact_radius {K : Set Z} (hk : IsCompact K) {P : ℝ → Z → Prop}
    (mono : ∀ {x : Z} {r s : ℝ}, 0 < s → s ≤ r → P r x → P s x)
    (near : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in 𝓝 z, P r x) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, P r z := by
  refine hk.induction_on (p := fun s ↦ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ s, P r z) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,by simp⟩
  · rintro s t h ⟨r,hr,e⟩
    exact ⟨r,hr,fun z hz ↦ e z (h hz)⟩
  · rintro s t ⟨r,hr,e⟩ ⟨q,hq,f⟩
    have h := lt_min hr hq
    refine ⟨min r q,h,fun z hz ↦ ?_⟩
    rcases hz with hs | ht
    · exact mono h (min_le_left _ _) (e z hs)
    · exact mono h (min_le_right _ _) (f z ht)
  · intro z hz
    obtain ⟨r,hr,h⟩ := near z hz
    exact ⟨{x | P r x}, mem_nhdsWithin_of_mem_nhds h,r,hr,fun _ hx ↦ hx⟩

/-- Apply this to the closed complement of a tubular neighborhood. -/
theorem outside {K : Set Z} (hk : IsCompact K) {f : Z × ℝ → ℝ}
    (hf : ∀ z ∈ K, ContinuousAt f (z,0)) (hp : ∀ z ∈ K, 0 < f (z,0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, ∀ t : ℝ, |t| < r → r ≤ f (z,t) := by
  apply compact_radius hk (P := fun r z ↦ ∀ t : ℝ, |t| < r → r ≤ f (z,t))
  · exact fun _ h H t ht ↦ h.trans (H t (ht.trans_le h))
  intro z hz
  have h := hp z hz
  have he : ∀ᶠ q in 𝓝 (z, (0 : ℝ)), f (z,0) / 2 < f q :=
    (hf z hz).eventually (Ioi_mem_nhds (half_lt_self h))
  obtain ⟨s,hs,g⟩ := prod_radius he
  refine ⟨min s (f (z,0) / 2),lt_min hs (half_pos h),?_⟩
  filter_upwards [g] with x hx
  intro t ht
  apply (min_le_right _ _).trans
  exact (hx t (by rw [Real.norm_eq_abs]; exact (lt_min_iff.mp ht).1)).le

end Hopf.Tube
