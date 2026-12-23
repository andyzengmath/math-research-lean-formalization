import Hopf.ArticleShearMap
import Hopf.CheegerEquator
import Hopf.CheegerFamily

/-!
# A uniform curvature gap outside any neighborhood of the equatorial planes

On normalized frames over the closed complement, the squared height has a positive lower
bound. The height comparison thus gives a quartic curvature gap, and the uniform Taylor
estimate absorbs the change of curvature after applying the shear.
-/

noncomputable section

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

private theorem exterior_height {U : Set Plane} (ho : IsOpen U)
    (hu : ∀ P, Equatorial P → P ∈ U) :
    ∃ m : ℝ, 0 < m ∧ ∀ P ∉ U, ∃ x : Frame ℝ,
      plane x = P ∧ columns x ∈ normalFrames ∧ m ≤ heightSq (columns x) := by
  let frame (z : normalFrames) : Frame ℝ :=
    ⟨z.val.1, z.val.2.1, z.val.2.2, z.property.1, z.property.2.1, z.property.2.2.1,
      normal_frame _ z.property⟩
  have hf : Continuous frame := continuous_induced_rng.mpr continuous_subtypeVal
  let K := (plane ∘ frame) ⁻¹' Uᶜ
  let : CompactSpace normalFrames := isCompact_iff_compactSpace.mp compact_normalFrames
  have hK : IsCompact K := (ho.isClosed_compl.preimage (plane_continuous.comp hf)).isCompact
  have pos (z : normalFrames) (hz : z ∈ K) : 0 < heightSq z.val := by
    apply lt_of_le_of_ne (heightSq_nonneg _)
    exact fun e ↦ hz (hu _ ((equatorial_iff (frame z)).mpr e.symm))
  obtain ⟨m, hm, lower⟩ :=
    hK.exists_forall_le' (heightSq_continuous.comp continuous_subtypeVal).continuousOn pos
  refine ⟨m, hm, ?_⟩
  intro P hP
  obtain ⟨x, rfl⟩ := plane_surjective P
  obtain ⟨a, b, c, ha, hc, hn⟩ := normalize_frame x
  let z : normalFrames := ⟨_, hn⟩
  have eq : plane (frame z) = plane x := by
    refine plane_eq_iff.mpr ⟨rfl, a, 0, b, c, ?_, ?_, rfl⟩
    · simpa using mul_ne_zero ha hc
    · simp [frame, z]
  have hz : z ∈ K := by
    change plane (frame z) ∉ U
    rwa [eq]
  exact ⟨frame z, eq, hn, lower z hz⟩

attribute [local irreducible] sec heightSq familySection curve

/-- Both curvature estimates hold with one choice of constants over the entire exterior. -/
theorem exterior_gap {U : Set Plane} (ho : IsOpen U) (hu : ∀ P, Equatorial P → P ∈ U) :
    ∃ b ε c : ℝ, 0 < b ∧ 0 < ε ∧ 0 < c ∧ ∀ t r : ℝ, 0 < t → t < ε → |r| ≤ c*t^4 →
      ∀ P ∉ U, b*t^4 ≤ 2*familySection t 0 P ∧
        b*t^4/2 ≤ 2*familySection t r (planeShear r P) := by
  obtain ⟨m, hm, height⟩ := exterior_height ho hu
  obtain ⟨β, d, hβ, hd, compare⟩ := global_height
  obtain ⟨M, δ, hM, hδ, taylor⟩ := curvature_taylor
  let b := β * m / 9
  have hb : 0 < b := by
    dsimp [b]
    positivity
  let c := min 1 (b / M)
  have hc : 0 < c := lt_min zero_lt_one (div_pos hb hM)
  have hcM : c * M ≤ b := (le_div_iff₀ hM).mp (min_le_right _ _)
  refine ⟨b, min d (min δ 1), c, hb, lt_min hd (lt_min hδ zero_lt_one), hc, ?_⟩
  intro t r ht he hr P hP
  obtain ⟨htd, htδ, ht₁⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).mp he
  have small : t^4 ≤ t := by
    simpa using pow_le_pow_of_le_one ht.le ht₁.le (show 1 ≤ 4 by decide)
  have hr' : |r| ≤ t := calc
    |r| ≤ c*t^4 := hr
    _ ≤ 1*t^4 := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    _ ≤ t := by simpa using small
  obtain ⟨x, rfl, hn, hx⟩ := height P hP
  rw [planeShear_frame (hr'.trans_lt ht₁), family_section, family_section]
  have est := (compare t (by rwa [abs_of_pos ht])).2 x hn
  unfold heightBound at est
  have first : b*t^4 ≤ 2*sec t 0 x := by
    dsimp [b]
    linarith only [est, background_nonneg x, mul_le_mul_of_nonneg_left hx
      (show 0 ≤ β*t^4 by positivity)]
  have err := (taylor t r (by rwa [abs_of_pos ht]) (hr'.trans_lt htδ) x).1
  rw [curve_eq t x (hr'.trans_lt ht₁)] at err
  have cost : M*|r| ≤ b*t^4 := calc
    M*|r| ≤ M*(c*t^4) := mul_le_mul_of_nonneg_left hr hM.le
    _ = (c*M)*t^4 := by ring
    _ ≤ b*t^4 := mul_le_mul_of_nonneg_right hcM (by positivity)
  exact ⟨first, by linarith only [(abs_le.mp err).1, cost, first,
    show 0 ≤ b*t^4 by positivity]⟩

end Hopf.Ambient.Article
