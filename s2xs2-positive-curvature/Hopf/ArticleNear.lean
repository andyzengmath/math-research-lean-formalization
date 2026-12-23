import Hopf.ArticleCoercivity

/-!
# One open neighborhood of all equatorial planes
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

variable {b R δ C : ℝ} {hb : Reduction.Window directions b} {s : Reduction.Motion}

/-- Give each equatorial plane a neighborhood in the actual normal tube. -/
theorem near_equator (hb : Reduction.Window directions b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ U : Set Plane, IsOpen U ∧ (∀ P, Equatorial P → P ∈ U) ∧
      ∀ P ∈ U, ∃ z : Axes, tilt z < ρ ∧ ∃ v : Four, ‖v‖ < ρ ∧ project hb (z,v) = P := by
  let V : Set Points := {p | tilt p.1 < ρ ∧ ‖p.2‖ < ρ}
  refine ⟨interior (project hb '' V),isOpen_interior,?_,?_⟩
  · intro P hp
    obtain ⟨z,rfl,hz⟩ := north_axis hp
    rw [← project_zero hb, mem_interior_iff_mem_nhds]
    apply (project_local directions_normal hb z).2.self_of_nhds
    apply Filter.image_mem_map
    have hc : Continuous tilt :=
      ((continuous_iff_continuousAt.mpr fun u ↦
        (tilt_smooth u).continuousAt).comp continuous_subtypeVal).sqrt
    have ho : IsOpen V :=
      (isOpen_lt (hc.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    exact ho.mem_nhds (show (z,(0 : Four)) ∈ V by
      simpa [V,tilt,tiltSq,hz,eA,eB,eC,dot] using hρ)
  · intro P hp
    obtain ⟨⟨z,v⟩,⟨hz,hv⟩,he⟩ := interior_subset hp
    exact ⟨z,hz,v,hv,he⟩

attribute [local irreducible] familySection sharpValue

theorem tube_lower (law : ProfileLaw hb R δ C s) :
    ∃ (U : Set Plane) (ε c k : ℝ), IsOpen U ∧ (∀ P, Equatorial P → P ∈ U) ∧
      0 < ε ∧ 0 < c ∧ 0 < k ∧
      ∀ t r : ℝ, 0 < t → t < ε → |r| ≤ c*t^4 → ∀ P ∈ U,
        (16/9 - k*t)*r^2*t^3 ≤ sharpValue t P r := by
  obtain ⟨ε,ρ,c,a,K,hε,hρ,_,hc,ha,hK,h⟩ := recentered_lower law
  obtain ⟨U,ho,hu,hv⟩ := near_equator hb hρ
  refine ⟨U,ε,c,3*K,ho,hu,hε,hc,by positivity,?_⟩
  intro t r ht he hr P hp
  obtain ⟨z,hz,v,hw,rfl⟩ := hv P hp
  exact (le_add_of_nonneg_left (by positivity)).trans (h t r ht he hr z hz v hw).2

end Hopf.Ambient.Article
