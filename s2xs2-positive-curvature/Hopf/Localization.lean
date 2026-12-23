import Hopf.Coefficients
import Hopf.Density
import Hopf.FromScaled
import Hopf.AxisCurvature

/-!
# A local criterion at the potentially nonpositive background frames

Each limiting frame can have its own neighborhood and multiplier. First
make the multiplier uniform on the compact normalized slice. Only then
pass to collinear pairs and arbitrary independent tangent frames.
-/

open Filter
open scoped Topology

namespace Hopf.Ambient

attribute [local irreducible] sec firstCoeff secondCoeff scaledAt baseValue

/-- Neighborhoods are taken at every indicated limit, including the two
collinear loci. Only nearby noncollinear frames enter the inequalities. -/
def LocalControl : Prop :=
  ∀ z ∈ normalFrames, baseValue 0 z ≤ 0 → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ p : ℝ × FrameData in 𝓝 (0, z),
      0 < p.1 → p.2 ∈ normalFrames → offDiagonal p.2.1 → scaledAt M p.1 p.2

/-- Uniform scaled estimates in the unnormalized frame variables. -/
def ScaledControl : Prop :=
  ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ x : Frame ℝ,
    Scaled M t (18 * sec t 0 x) (firstCoeff t x) (secondCoeff t x)

private theorem at_each (h : LocalControl) (z : FrameData) (hz : z ∈ normalFrames) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p : ℝ × FrameData in 𝓝 (0, z),
      0 < p.1 → p.2 ∈ normalFrames → offDiagonal p.2.1 → scaledAt M p.1 p.2 := by
  rcases le_or_gt (baseValue 0 z) 0 with low | high
  · exact h z hz low
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [scaled_near_positive hz high] with p hp
    exact fun _ _ _ ↦ hp

/-- The reciprocal of the multiplier is an auxiliary compactness parameter.
The point (0,0) is the limit of positive times and arbitrarily large multipliers. -/
theorem uniform_offDiagonal (h : LocalControl) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ z ∈ normalFrames, offDiagonal z.1 → scaledAt M t z := by
  let P (p : ℝ × ℝ) (z : FrameData) :=
    0 < p.1 → 0 < p.2 → z ∈ normalFrames → offDiagonal z.1 → scaledAt p.2⁻¹ p.1 z
  have near (z : FrameData) (hz : z ∈ normalFrames) :
      ∀ᶠ q : (ℝ × ℝ) × FrameData in 𝓝 ((0, 0), z), P q.1 q.2 := by
    obtain ⟨M, hM, hm⟩ := at_each h z hz
    have a : ContinuousAt (fun q : (ℝ × ℝ) × FrameData ↦ (q.1.1, q.2)) ((0, 0), z) :=
      continuousAt_fst.fst.prodMk continuousAt_snd
    have b : ContinuousAt (fun q : (ℝ × ℝ) × FrameData ↦ q.1.2) ((0, 0), z) :=
      continuousAt_fst.snd
    filter_upwards [a.eventually hm, b.eventually_lt continuousAt_const (inv_pos.mpr hM)]
      with q eq small
    intro ht hs hz' off
    have le : M ≤ q.1.2⁻¹ := (le_inv_comm₀ hM hs).mpr small.le
    have base : scaledAt M q.1.1 q.2 := eq ht hz' off
    unfold scaledAt at base ⊢
    exact base.mono hM ht le
  have u := compact_normalFrames.eventually_forall_of_forall_eventually (P := P) near
  obtain ⟨δ, hd, hull⟩ := Metric.eventually_nhds_iff.mp u
  have hh := half_pos hd
  refine ⟨(δ/2)⁻¹, δ, inv_pos.mpr hh, hd, ?_⟩
  intro t ht he z hz
  have inside : dist (t, δ/2) (0, 0) < δ := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_of_pos ht,
      abs_of_pos hh] using And.intro he (half_lt_self hd)
  exact hull inside z hz ht hh hz

/-- The same two inequalities on every independent tangent frame. -/
theorem scaledControl_of_local (h : LocalControl) : ScaledControl := by
  obtain ⟨M, δ, hM, hd, bound⟩ := uniform_offDiagonal h
  obtain ⟨d, hd', hg⟩ := admissible_box
  refine ⟨M, min δ d, hM, lt_min hd hd', ?_⟩
  intro t ht he x
  obtain ⟨le, small⟩ := lt_min_iff.mp he
  have ha := hg t 0 ((abs_of_pos ht).trans_lt small) (by rwa [abs_zero])
  obtain ⟨z, hz, heq⟩ := normalize_coefficients x
  have scaled : scaledAt M t z := by
    apply @scaled_of_closure M t ha z hz _ (offDiagonal_dense z hz)
    rintro w ⟨hw, off⟩
    exact bound t ht le w hw off
  obtain ⟨h₀, h₁, h₂⟩ := heq t
  unfold scaledAt at scaled
  rwa [h₀, h₁, h₂] at scaled

theorem spatial_of_scaled (h : ScaledControl) :
    ∃ a m δ : ℝ, Constants a m ∧ 0 < δ ∧ SpatialBounds a m δ := by
  obtain ⟨M, d, hM, hd, h⟩ := h
  refine ⟨1/2, 16+4*M, d, ⟨by norm_num, by norm_num, by linarith⟩, hd, ?_⟩
  exact fun t ht he x ↦ Or.inr (local_of_scaled hM ht (h t ht he x))

theorem theoremI_of_local_control (h : LocalControl) : CurvatureConclusion := by
  obtain ⟨_, _, _, hc, hd, hs⟩ := spatial_of_scaled (scaledControl_of_local h)
  exact theoremI_of_spatial hc hd hs

end Hopf.Ambient
