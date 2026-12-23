import Hopf.LatitudeRegion
import Hopf.LatitudeCalculus

/-!
# Longitude and its smooth local lifts on the equatorial tube
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

private def anglePoint (a : ℝ) : V3 ℝ := (Real.cos a, Real.sin a, 0)

private theorem exists_angle {v : V3 ℝ} (hv : 0 < radiusSq v) :
    ∃ a, Real.cos a = v.1 / √(radiusSq v) ∧ Real.sin a = v.2.1 / √(radiusSq v) := by
  apply circle_angle
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hv.le]
  exact div_self hv.ne'

private def chosenAngle (v : V3 ℝ) : ℝ :=
  if hv : 0 < radiusSq v then (exists_angle hv).choose else 0

private theorem chosenAngle_spec {v : V3 ℝ} (hv : 0 < radiusSq v) :
    Real.cos (chosenAngle v) = v.1 / √(radiusSq v) ∧
      Real.sin (chosenAngle v) = v.2.1 / √(radiusSq v) := by
  rw [chosenAngle, dite_eq_left hv]
  exact (exists_angle hv).choose_spec

/-- A choice of the longitudes of both horizontal projections. -/
def longitude (p : E) : Param := (chosenAngle p.1, chosenAngle p.2)

private theorem angle_chart (u s : ℝ) (hs : 0 < Real.cos s) :
    anglePoint (chosenAngle (Real.cos s * Real.cos u, Real.cos s * Real.sin u, Real.sin s)) =
      anglePoint u := by
  let v : V3 ℝ := (Real.cos s * Real.cos u, Real.cos s * Real.sin u, Real.sin s)
  have hr : radiusSq v = Real.cos s ^ 2 := radius_circle u s
  have hv : 0 < radiusSq v := hr.symm ▸ sq_pos_of_pos hs
  obtain ⟨hc, ht⟩ := chosenAngle_spec hv
  rw [hr, Real.sqrt_sq hs.le] at hc ht
  change anglePoint (chosenAngle v) = anglePoint u
  simp [anglePoint, hc, ht, v, hs.ne']

theorem longitude_chart {y : Normal.Space} (hy : inside y.2) :
    belt (longitude (chart y)) = belt y.1 :=
  Prod.ext (angle_chart _ _ hy.cos.1) (angle_chart _ _ hy.cos.2)

private theorem smooth_angle_coords {p : V3 ℝ} (hp : 0 < radiusSq p) :
    ContDiffAt ℝ ∞ (fun v ↦ Real.cos (chosenAngle v)) p ∧
      ContDiffAt ℝ ∞ (fun v ↦ Real.sin (chosenAngle v)) p := by
  have hr : ContDiffAt ℝ ∞ radiusSq p := by unfold radiusSq; fun_prop
  have he : ∀ᶠ v in 𝓝 p, 0 < radiusSq v :=
    continuousAt_const.eventually_lt hr.continuousAt hp
  have hs := hr.sqrt hp.ne'
  have hn := (Real.sqrt_pos.2 hp).ne'
  exact ⟨(contDiffAt_fst.div hs hn).congr_of_eventuallyEq
      (he.mono fun _ hv ↦ (chosenAngle_spec hv).1),
    (contDiffAt_snd.fst.div hs hn).congr_of_eventuallyEq
      (he.mono fun _ hv ↦ (chosenAngle_spec hv).2)⟩

private theorem anglePoint_lift (a b : ℝ) (hc : 0 ≤ Real.cos (b - a)) :
    anglePoint (a + Real.arcsin (Real.sin (b - a))) = anglePoint b := by
  have hs := Real.sin_arcsin (Real.neg_one_le_sin (b - a)) (Real.sin_le_one _)
  have ht : Real.cos (Real.arcsin (Real.sin (b - a))) = Real.cos (b - a) := by
    rw [Real.cos_arcsin, ← Real.cos_sq', Real.sqrt_sq hc]
  calc
    _ = anglePoint (a + (b - a)) := by
      simp only [anglePoint, Real.cos_add, Real.sin_add, hs, ht]
    _ = _ := by rw [show a + (b - a) = b by ring]

private theorem local_angle {p : V3 ℝ} (hp : 0 < radiusSq p) :
    ∃ f : V3 ℝ → ℝ, ContDiffAt ℝ ∞ f p ∧
      ∀ᶠ v in 𝓝 p, anglePoint (f v) = anglePoint (chosenAngle v) := by
  let a := chosenAngle p
  let s := fun v ↦ Real.sin (chosenAngle v - a)
  let c := fun v ↦ Real.cos (chosenAngle v - a)
  obtain ⟨hx, hy⟩ := smooth_angle_coords hp
  have hs : ContDiffAt ℝ ∞ s p := by
    simp only [s, Real.sin_sub]
    exact (hy.mul contDiffAt_const).sub (hx.mul contDiffAt_const)
  have hc : ContDiffAt ℝ ∞ c p := by
    simp only [c, Real.cos_sub]
    exact (hx.mul contDiffAt_const).add (hy.mul contDiffAt_const)
  have hs₀ : s p = 0 := by simp [s, a]
  have hc₀ : 0 < c p := by simp [c, a]
  refine ⟨fun v ↦ a + Real.arcsin (s v), contDiffAt_const.add ?_, ?_⟩
  · exact (Real.contDiffAt_arcsin (by rw [hs₀]; norm_num) (by rw [hs₀]; norm_num)).comp p hs
  · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hc₀] with v hv
    exact anglePoint_lift a (chosenAngle v) hv.le

theorem local_longitude {p : E} (hp : visible p) :
    ∃ a : E → Param, ContDiffAt ℝ ∞ a p ∧ ∀ᶠ q in 𝓝 p, belt (a q) = belt (longitude q) := by
  obtain ⟨a, ha, he⟩ := local_angle hp.1
  obtain ⟨b, hb, hf⟩ := local_angle hp.2
  refine ⟨fun q ↦ (a q.1, b q.2), (ha.comp p contDiffAt_fst).prodMk (hb.comp p contDiffAt_snd),
    ?_⟩
  filter_upwards [(continuous_fst.tendsto p).eventually he,
    (continuous_snd.tendsto p).eventually hf] with q h₁ h₂
  exact Prod.ext h₁ h₂

end Hopf.Ambient.Latitude
