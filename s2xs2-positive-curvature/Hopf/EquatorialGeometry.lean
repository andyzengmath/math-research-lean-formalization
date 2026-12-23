import Hopf.AngularGeodesic
import Hopf.EquatorPatch
import Hopf.LocalAngularInterval

/-!
# The equatorial surface in centered charts

Every sufficiently small longitude patch contains all nearby
equatorial points. The angular velocities exhaust its tangent plane.
The induced metric is locally constant and the ambient covariant
acceleration of every straight longitude line vanishes at its center.
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

theorem longitude_patch {p : E} (hp : unitSphereProduct p) (he : aligned eC p) :
    (∃ U ∈ 𝓝 (0 : ℝ × ℝ), InjOn (fun s ↦ chart p (longitude p s)) U) ∧
    ∀ U ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ y in 𝓝 p, unitSphereProduct y → aligned eC y →
      ∃ s ∈ U, chart p (longitude p s) = y := by
  obtain ⟨hs,h0,hd⟩ := turn_center
  obtain ⟨d,hd',inj,cover⟩ := angular_interval hs h0 hd
  obtain ⟨f,hf,zero,read,patch⟩ := equator_patch hp he
  constructor
  · have hi : Ioo (-d) d ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hd') hd'
    refine ⟨Ioo (-d) d ×ˢ Ioo (-d) d, prod_mem_nhds hi hi, ?_⟩
    intro s h t k e
    have w := congrArg f e
    change f (chart p (longitude p s)) = f (chart p (longitude p t)) at w
    rw [longitude, longitude, read, read, Prod.mk.injEq] at w
    exact Prod.ext (inj h.1 k.1 w.1) (inj h.2 k.2 w.2)
  · intro U hU
    obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp hU
    have ca : Tendsto (fun y ↦ (f y).1) (𝓝 p) (𝓝 0) := by
      simpa only [zero] using! hf.fst.tendsto
    have cb : Tendsto (fun y ↦ (f y).2) (𝓝 p) (𝓝 0) := by
      simpa only [zero] using! hf.snd.tendsto
    filter_upwards [patch, ca.eventually (cover A hA), cb.eventually (cover B hB)]
      with y hy ha hb
    intro uy ey
    obtain ⟨a,ma,ea⟩ := ha
    obtain ⟨b,mb,eb⟩ := hb
    refine ⟨(a,b), sub ⟨ma,mb⟩, ?_⟩
    simp only [longitude, ea, eb]
    exact hy uy ey

/-- The local metric and the ambient geodesic equation, at a variable center. -/
def FlatGeodesic (t : ℝ) (p : E) : Prop :=
  longitude p 0 = 0 ∧ ContDiffAt ℝ ∞ (longitude p) 0 ∧
  Independent (Eu p) (Ev p) ∧
  (∀ w, tangentAt p w → aligned eC w → ∃ a b : ℝ, w = a • Eu p + b • Ev p) ∧
  (∃ U ∈ 𝓝 (0 : ℝ × ℝ), InjOn (fun s ↦ chart p (longitude p s)) U) ∧
  (∀ U ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ y in 𝓝 p, unitSphereProduct y → aligned eC y →
    ∃ s ∈ U, chart p (longitude p s) = y) ∧
  (∀ᶠ s in 𝓝 (0 : ℝ × ℝ),
    let z := longitude p s
    let u := fderiv ℝ (longitude p) s (1,0)
    let v := fderiv ℝ (longitude p) s (0,1)
    unitSphereProduct (chart p z) ∧ aligned eC (chart p z) ∧
      chartMetric t 0 p z u u = 9/8 ∧ chartMetric t 0 p z u v = -3/8 ∧
      chartMetric t 0 p z v v = 9/8) ∧
  ∀ d : ℝ × ℝ, let y := fun s : ℝ ↦ longitude p (s • d)
    deriv y 0 = d.1 • Eu p + d.2 • Ev p ∧
    deriv (deriv y) 0 + gamma (chartMetric t 0 p) (y 0) (deriv y 0) (deriv y 0) = 0

theorem flat_geodesic {t : ℝ} (ht : Admissible t 0) {p : E}
    (hp : unitSphereProduct p) (he : aligned eC p) : FlatGeodesic t p := by
  obtain ⟨h0,hs,hf⟩ := longitude_center p
  obtain ⟨inj,cover⟩ := longitude_patch hp he
  refine ⟨h0, hs, (equatorFrame p hp he.1 he.2).independent, ?_, inj, cover,
    longitude_metric t hp he, fun d ↦ ⟨?_, longitude_acceleration ht hp he d⟩⟩
  · exact fun w hw ew ↦ fixed_angular p hp he.1 he.2 w hw ((mirror_fixed_iff _).mpr ew)
  · have hd : HasDerivAt (fun s : ℝ ↦ s • d) d 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const d
    have k := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
      (by simp)
    exact k.deriv.trans (hf d.1 d.2)

end Hopf.Ambient.Deformation
