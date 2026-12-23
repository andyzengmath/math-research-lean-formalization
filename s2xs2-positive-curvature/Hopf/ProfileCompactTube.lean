import Hopf.TubeCompact

/-!
# Uniform openness and identifications on a compact tube
-/

open Filter Set
open scoped Topology

namespace Hopf.Ambient.Reduction

variable {Z V Y : Type} [TopologicalSpace Z] [CompactSpace Z]
  [NormedAddCommGroup V] [TopologicalSpace Y] [T2Space Y]

private theorem uniform_tube_radius {P : Z × V → Prop}
    (h : ∀ z, ∀ᶠ p in 𝓝 (z, (0 : V)), P p) :
    ∃ r : ℝ, 0 < r ∧ ∀ z w, ‖w‖ < r → P (z, w) := by
  obtain ⟨r, hr, hP⟩ := Hopf.Tube.compact_radius (K := univ) isCompact_univ
    (P := fun r z ↦ ∀ w : V, ‖w‖ < r → P (z, w))
    (fun _ hsr H w hw ↦ H w (hw.trans_le hsr))
    (fun z _ ↦ Hopf.Tube.prod_radius (h z))
  exact ⟨r, hr, fun z ↦ hP z (mem_univ z)⟩

/-- All smaller tubes have open image, and equal images in the common tube differ
at most by the given symmetry. -/
theorem compact_tube [NormedSpace ℝ V] (π : Z × V → Y) (σ : Z × V → Z × V)
    (hs : Continuous σ) (he : ∀ p, π (σ p) = π p)
    (hc : ∀ z, ContinuousAt π (z, 0))
    (hf : ∀ z y, π (z, 0) = π (y, 0) → (z, (0 : V)) = (y, 0) ∨ (z, (0 : V)) = σ (y, 0))
    (hi : ∀ z, ∀ᶠ a : (Z × V) × (Z × V) in 𝓝 ((z, 0), (z, 0)),
      π a.1 = π a.2 → a.1 = a.2)
    (ho : ∀ z, ∀ᶠ p in 𝓝 (z, (0 : V)), 𝓝 (π p) ≤ Filter.map π (𝓝 p)) :
    ∃ d : ℝ, 0 < d ∧ (∀ r : ℝ, r ≤ d → IsOpen (π '' {p | ‖p.2‖ < r})) ∧
      ∀ p q : Z × V, ‖p.2‖ < d → ‖q.2‖ < d → π p = π q → p = q ∨ p = σ q := by
  let R (p q : Z × V) := π p = π q → p = q ∨ p = σ q
  have hpair (z y : Z) : ∀ᶠ a : (Z × V) × (Z × V) in 𝓝 ((z, 0), (y, 0)), R a.1 a.2 := by
    by_cases h : π (z, 0) = π (y, 0)
    · rcases hf z y h with hz | hσ
      · obtain rfl : z = y := congrArg Prod.fst hz
        exact (hi z).mono fun _ ha e ↦ Or.inl (ha e)
      · have ht : Tendsto (fun a : (Z × V) × (Z × V) ↦ (a.1, σ a.2))
            (𝓝 ((z, 0), (y, 0))) (𝓝 ((z, 0), σ (y, 0))) :=
          (continuous_fst.prodMk (hs.comp continuous_snd)).tendsto _
        rw [← hσ] at ht
        filter_upwards [ht.eventually (hi z)] with a ha
        exact fun e ↦ Or.inr (ha (e.trans (he a.2).symm))
    · have hne : ∀ᶠ a : (Z × V) × (Z × V) in 𝓝 ((z, 0), (y, 0)), π a.1 ≠ π a.2 := by
        apply not_frequently.mp
        intro hfreq
        exact h (tendsto_nhds_unique_of_frequently_eq
          ((hc z).tendsto.comp (continuous_fst.tendsto ((z, (0 : V)), (y, (0 : V)))))
          ((hc y).tendsto.comp (continuous_snd.tendsto ((z, (0 : V)), (y, (0 : V))))) hfreq)
      exact hne.mono fun _ ha e ↦ (ha e).elim
  let pair (a : (Z × Z) × (V × V)) := ((a.1.1, a.2.1), (a.1.2, a.2.2))
  have hcont : Continuous pair :=
    ((continuous_fst.fst).prodMk continuous_snd.fst).prodMk
      (continuous_fst.snd.prodMk continuous_snd.snd)
  obtain ⟨s, hs0, hsep⟩ := uniform_tube_radius
    (P := fun a : (Z × Z) × (V × V) ↦ R (pair a).1 (pair a).2)
    (fun z ↦ (hcont.tendsto (z, 0)).eventually (hpair z.1 z.2))
  obtain ⟨t, ht0, hopen⟩ := uniform_tube_radius ho
  refine ⟨min s t, lt_min hs0 ht0, ?_, ?_⟩
  · intro r hr
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨p, hp, rfl⟩
    have hu : IsOpen {q : Z × V | ‖q.2‖ < r} :=
      isOpen_lt continuous_snd.norm continuous_const
    exact hopen p.1 p.2 (lt_of_lt_of_le hp (hr.trans (min_le_right _ _)))
      (image_mem_map (hu.mem_nhds hp))
  · intro p q hp hq
    apply hsep (p.1, q.1) (p.2, q.2)
    exact max_lt ((lt_min_iff.mp hp).1) ((lt_min_iff.mp hq).1)

end Hopf.Ambient.Reduction
