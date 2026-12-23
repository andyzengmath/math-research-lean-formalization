import Hopf.Equator
import Hopf.FlatPlane

/-!
# Longitude coordinates on the equatorial torus

Changing each stereographic parameter to longitude gives a constant induced metric.
At every equatorial base point, each straight longitude line has zero covariant acceleration.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger Filter
open scoped Topology ContDiff

/-- The centered stereographic parameter for an angular displacement. -/
def turnParameter (s : ℝ) : ℝ := 2 * Real.sin s / (1 + Real.cos s)

/-- The two longitude displacements in the fixed tangent space at the chart center. -/
def longitude (p : E) (s : ℝ × ℝ) : E :=
  turnParameter s.1 • Eu p + turnParameter s.2 • Ev p

private theorem turn_zero : turnParameter 0 = 0 := by simp [turnParameter]

private theorem den_near {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hx : f x = 0) : ∀ᶠ y in 𝓝 x, 1 + Real.cos (f y) ≠ 0 := by
  have hc : ContinuousAt (fun y ↦ 1 + Real.cos (f y)) x := by fun_prop
  exact hc.eventually_ne (by norm_num [hx])

private theorem turn_deriv {s : ℝ} (h : 1 + Real.cos s ≠ 0) :
    HasDerivAt turnParameter (1 + turnParameter s ^ 2 / 4) s := by
  apply (((Real.hasDerivAt_sin s).const_mul 2).div ((Real.hasDerivAt_cos s).const_add 1)
    h).congr_deriv
  dsimp [turnParameter]
  field_simp [h]
  nlinarith [Real.sin_sq_add_cos_sq s]

theorem turn_center :
    ContDiffAt ℝ ∞ turnParameter 0 ∧ turnParameter 0 = 0 ∧ deriv turnParameter 0 = 1 := by
  refine ⟨?_, turn_zero, ?_⟩
  · unfold turnParameter
    fun_prop (disch := norm_num)
  · simpa [turn_zero] using (turn_deriv (s := 0) (by norm_num)).deriv

private theorem longitude_fderiv (p : E) {s : ℝ × ℝ} (h₁ : 1 + Real.cos s.1 ≠ 0)
    (h₂ : 1 + Real.cos s.2 ≠ 0) (d : ℝ × ℝ) :
    fderiv ℝ (longitude p) s d = ((1 + turnParameter s.1 ^ 2 / 4) * d.1) • Eu p +
      ((1 + turnParameter s.2 ^ 2 / 4) * d.2) • Ev p := by
  have h₁' := (turn_deriv h₁).comp_hasFDerivAt s (hasFDerivAt_fst (𝕜 := ℝ) (p := s))
  have h₂' := (turn_deriv h₂).comp_hasFDerivAt s (hasFDerivAt_snd (𝕜 := ℝ) (p := s))
  have hl := (h₁'.smul_const (Eu p)).add (h₂'.smul_const (Ev p))
  rw [show fderiv ℝ (longitude p) s = _ from hl.fderiv]
  simp

/-- Longitude is smooth at the center and its two differential columns are the angular frame. -/
theorem longitude_center (p : E) :
    longitude p 0 = 0 ∧ ContDiffAt ℝ ∞ (longitude p) 0 ∧
      ∀ a b : ℝ, fderiv ℝ (longitude p) 0 (a,b) = a • Eu p + b • Ev p := by
  have hn : (1 : ℝ) + Real.cos 0 ≠ 0 := by norm_num
  refine ⟨by simp [longitude, turn_zero], ?_, ?_⟩
  · unfold longitude turnParameter
    fun_prop (disch := norm_num)
  · intro a b
    simpa [turn_zero] using longitude_fderiv p (s := 0) hn hn (a,b)

private theorem angular_image {p : E} (hp : unitSphereProduct p) (he : aligned eC p)
    (a b : ℝ) :
    let z := a • Eu p + b • Ev p
    unitSphereProduct (chart p z) ∧ aligned eC (chart p z) := by
  dsimp only
  have hu : tangentAt p (Eu p) := (equatorFrame p hp he.1 he.2).hu
  have hv : tangentAt p (Ev p) := (equatorFrame p hp he.1 he.2).hv
  constructor
  · apply chart_unit _ _ hp
    apply tangent_of_radial_zero hp
    simp [radial_zero hu, radial_zero hv]
  · have h₁ : p.1.2.2 = 0 := by simpa [dot, eC] using he.1
    have h₂ : p.2.2.2 = 0 := by simpa [dot, eC] using he.2
    constructor <;> simp [chart, chart3, Eu, Ev, zero3, cross, eC, dot, h₁, h₂]

attribute [local irreducible] chartMetric

/-- Near zero longitude, both chart points remain equatorial and the angular metric is constant. -/
theorem longitude_metric (t : ℝ) {p : E} (hp : unitSphereProduct p) (he : aligned eC p) :
    ∀ᶠ s in 𝓝 (0 : ℝ × ℝ),
      let z := longitude p s
      let u := fderiv ℝ (longitude p) s (1,0)
      let v := fderiv ℝ (longitude p) s (0,1)
      unitSphereProduct (chart p z) ∧ aligned eC (chart p z) ∧
        chartMetric t 0 p z u u = 9/8 ∧ chartMetric t 0 p z u v = -3/8 ∧
          chartMetric t 0 p z v v = 9/8 := by
  filter_upwards [den_near continuous_fst.continuousAt rfl,
    den_near continuous_snd.continuousAt rfl] with s h₁ h₂
  dsimp only
  let a := turnParameter s.1
  let b := turnParameter s.2
  obtain ⟨hp', he'⟩ := angular_image hp he a b
  refine ⟨hp', he', ?_⟩
  obtain ⟨huu, huv, hvv⟩ := angular_metric t p hp he.1 he.2 a b
  have hu := longitude_fderiv p h₁ h₂ (1, 0)
  have hv := longitude_fderiv p h₁ h₂ (0, 1)
  simp only [mul_one, mul_zero, zero_smul, add_zero, zero_add] at hu hv
  rw [hu, hv]
  have ha : 1 + a ^ 2 / 4 ≠ 0 := by positivity
  have hb : 1 + b ^ 2 / 4 ≠ 0 := by positivity
  dsimp only [a, b] at huu huv hvv
  simp only [longitude, map_smul, smul_apply, smul_eq_mul, huu, huv, hvv]
  dsimp [a, b] at ha hb
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha, hb]

private def lineSpeed (a s : ℝ) : ℝ := (1 + turnParameter (s * a) ^ 2 / 4) * a

private theorem line_deriv (a s : ℝ) (h : 1 + Real.cos (s * a) ≠ 0) :
    HasDerivAt (fun r ↦ turnParameter (r * a)) (lineSpeed a s) s := by
  change HasDerivAt (turnParameter ∘ fun r : ℝ ↦ r * a) ((1 + turnParameter (s * a) ^ 2 / 4) * a) s
  exact HasDerivAt.comp s (h := fun r : ℝ ↦ r * a) (turn_deriv h) (hasDerivAt_mul_const a)

private theorem speed_deriv (a : ℝ) : HasDerivAt (lineSpeed a) 0 0 := by
  have h := line_deriv a 0 (by norm_num)
  change HasDerivAt (fun s : ℝ ↦ (1 + turnParameter (s * a) ^ 2 / 4) * a) 0 0
  simpa [turn_zero] using! (((h.fun_pow 2).div_const 4).const_add 1).mul_const a

private theorem longitude_line (p : E) (d : ℝ × ℝ) :
    let y := fun s : ℝ ↦ longitude p (s • d)
    deriv y 0 = d.1 • Eu p + d.2 • Ev p ∧ deriv (deriv y) 0 = 0 := by
  let y := fun s : ℝ ↦ longitude p (s • d)
  let v := fun s : ℝ ↦ lineSpeed d.1 s • Eu p + lineSpeed d.2 s • Ev p
  have hd : deriv y =ᶠ[𝓝 0] v := by
    filter_upwards [den_near (continuousAt_id.mul continuousAt_const) (zero_mul d.1),
      den_near (continuousAt_id.mul continuousAt_const) (zero_mul d.2)] with s h₁ h₂
    exact ((line_deriv d.1 s h₁).smul_const (Eu p) |>.add
      ((line_deriv d.2 s h₂).smul_const (Ev p))).deriv
  refine ⟨?_, hd.deriv_eq.trans ?_⟩
  · simpa [v, lineSpeed, turn_zero] using hd.eq_of_nhds
  · have hv := ((speed_deriv d.1).smul_const (Eu p)).add ((speed_deriv d.2).smul_const (Ev p))
    simpa only [v, Pi.add_apply, zero_smul, add_zero] using! hv.deriv

/-- Each straight longitude line has zero covariant acceleration at its equatorial center. -/
theorem longitude_acceleration {t : ℝ} (ht : Admissible t 0) {p : E}
    (hp : unitSphereProduct p) (he : aligned eC p) (d : ℝ × ℝ) :
    let y := fun s : ℝ ↦ longitude p (s • d)
    deriv (deriv y) 0 + gamma (chartMetric t 0 p) (y 0) (deriv y 0) (deriv y 0) = 0 := by
  obtain ⟨h₁, h₂⟩ := longitude_line p d
  dsimp only
  rw [h₂, h₁, zero_smul, (longitude_center p).1, zero_add]
  have hg := equator_gamma ht p hp he.1 he.2
  simp only [map_add, map_smul, add_apply, smul_apply,
    hg _ _ (.inl rfl) (.inl rfl), hg _ _ (.inl rfl) (.inr rfl),
    hg _ _ (.inr rfl) (.inl rfl), hg _ _ (.inr rfl) (.inr rfl), smul_zero, add_zero]

end Hopf.Ambient.Deformation
