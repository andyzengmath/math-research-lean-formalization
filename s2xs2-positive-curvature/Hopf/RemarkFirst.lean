import Hopf.RemarkGeodesic
import Hopf.RemarkVariation
import Hopf.RemarkNormal

/-!
# The time variation on every original torus
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface (Param eU eV d)

variable {g : Auxiliary.Field} {t b : ℝ} {z : Axes}

theorem angular_dU (z : Axes) :
    d eU (torusChart z.val) 0 = (angularFrame z.val z.property).u := by
  rw [d_torusChart z.property]
  change torusVector _ _ 1 0 = torusU _ _
  ext <;> simp [torusVector,torusU,scale3,zero3]

theorem angular_dV (z : Axes) :
    d eV (torusChart z.val) 0 = (angularFrame z.val z.property).v := by
  rw [d_torusChart z.property]
  change torusVector _ _ 0 1 = torusV _ _
  ext <;> simp [torusVector,torusV,scale3,zero3]

theorem FlatEntries.constant {H : E → Form} {z : Anchor} (h : FlatEntries H z) (i j : Param) :
    let I := Surface.entry (H ∘ torusChart z) (torusChart z) i j
    I =ᶠ[𝓝 0] fun _ ↦ I 0 := by
  dsimp only
  exact (h i j).trans (Eventually.of_forall fun _ ↦ (h i j).eq_of_nhds.symm)

attribute [local irreducible] frameSec secOf chartOf

theorem angular_variation (h : Regular g) (hv : Valid g b) (z : Axes)
    {τ : ℝ → ℝ} (hτ : ContDiffAt ℝ ∞ τ 0) (ht : |τ 0| < b)
    (hg : Geodesic (chartOf g (τ 0) z.val.1) z.val)
    (hr : ∀ i j, ∀ᶠ y in 𝓝 (0 : Param), deriv (fun s ↦
      g (τ s) (circle z.val y) (angularVector (circle z.val y,z.val.2) i)
        (angularVector (circle z.val y,z.val.2) j)) 0 = 0) :
    GaussVariation (fun s ↦ secOf g (anchorPlane z) (τ s)) := by
  let x := angularFrame z.val z.property
  let H (s : ℝ) := chartOf g (τ s) z.val.1
  let Q (_ : ℝ) := torusChart z.val
  let D (s : ℝ) := frameArea g (τ s) (columns x)
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) (0,(0:E)) :=
    h.joint hτ contDiffAt_const z.property.1
  have hQ := torusChart_smooth z.property
  have near := hτ.continuousAt.abs.eventually_lt continuousAt_const ht
  have hD : ContDiffAt ℝ ∞ D 0 :=
    smooth_area (u := fun _ ↦ x.u) (v := fun _ ↦ x.v)
      (h.joint hτ contDiffAt_const x.hp) contDiffAt_const contDiffAt_const
  apply gauss_variation (Q := Q) hh (hQ.comp (0,0) (f := Prod.snd) contDiffAt_snd)
    (fun _ ↦ torusChart_zero z.property) _ hD (h.frame_area_pos hv ht x).ne' _ hg.2
    (hg.1.constant) _
  · filter_upwards [near] with s hs
    exact ⟨(h.chart_smooth _ _ z.property.1).contDiffAt,h.chart_symm _ _ z.property.1,
      hv _ hs _ z.property.1,hQ⟩
  · filter_upwards [near] with s hs
    rw [angular_plane,h.frame,graphNum]
    dsimp only [Q]
    rw [angular_dU,angular_dV,frameSec]
    exact div_mul_cancel₀ _ (h.frame_area_pos hv hs x).ne'
  · intro i j
    filter_upwards [hr i j,torusChart_entry g z.property i j] with y hy he
    have eq : (fun s ↦ induced H Q s i j y) =
        fun s ↦ g (τ s) (circle z.val y) (angularVector (circle z.val y,z.val.2) i)
          (angularVector (circle z.val y,z.val.2) j) := funext fun s ↦ he (τ s)
    rwa [eq]


theorem TorusPath.first_sec (h : TorusPath g) (hv : Valid g b) (hb : 0 < b) (z : Axes) :
    secOf g (anchorPlane z) 0 = 0 ∧ HasDerivAt (secOf g (anchorPlane z)) 0 0 := by
  apply GaussVariation.stationary
  exact angular_variation h.regular hv z (τ := id) contDiffAt_id (by simpa using hb)
    (h.regular.initial_geodesic z.property)
    (fun i j ↦ Eventually.of_forall fun y ↦ (h.rate (circle_mem z.property y) i j).deriv)

theorem TorusPath.first_fixed (h : TorusPath g) (hv : Valid g b) (hb : 0 < b) (z : Axes) :
    deriv (fixedArea g (anchorPlane z)) 0 = 0 := by
  let x := angularFrame z.val z.property
  have hD : DifferentiableAt ℝ (areaRatio g (anchorPlane z)) 0 := by
    obtain ⟨D,hD,he⟩ := h.regular.smooth_scale b x 0 (by simpa using hb)
    have hd := hD.comp (0 : ℝ) (f := fun t ↦ (columns x,t)) (contDiffAt_const.prodMk contDiffAt_id)
    have eq : areaRatio g (anchorPlane z) = fun t ↦ D (columns x,t) := by
      rw [angular_plane]
      exact funext fun t ↦ (he x t).symm
    rw [eq]
    exact hd.differentiableAt (by simp)
  obtain ⟨hz,hd⟩ := h.first_sec hv hb z
  change deriv (areaRatio g (anchorPlane z) * secOf g (anchorPlane z)) 0 = 0
  rw [(hD.hasDerivAt.mul hd).deriv,hz,mul_zero,mul_zero,zero_add]

theorem TorusPath.first_third (h : TorusPath g) (hv : Valid g b) (hb : 0 < b) (z : Axes) :
    deriv (third g (anchorPlane z)) 0 = 0 := by
  change deriv (fun t ↦ secOf g (anchorPlane z) t / 3) 0 = 0
  rw [((h.first_sec hv hb z).2.div_const 3).deriv,zero_div]

theorem TorusPath.zero (h : TorusPath g) (hv : Valid g b) (ht : |t| < b)
    (P : Plane) (hp : Equatorial P) : secOf g P t = 0 := by
  obtain ⟨z,rfl,hm⟩ := north_axis hp
  exact (angular_variation h.regular hv z (τ := fun _ ↦ t) contDiffAt_const ht
    (h.equator hv ht z.property hm) (fun _ _ ↦ Eventually.of_forall fun _ ↦
      (hasDerivAt_const _ _).deriv)).stationary.1

theorem TorusPath.third_stationary (h : TorusPath g) (hb : Window directions b)
    (hv : Valid g b) : Stationary hb (third g) := by
  intro t ht
  have hf (P : Plane) (hp : Equatorial P) : third g P t = 0 := by
    rw [third,h.zero hv ht P hp,zero_div]
  have hr (x y : Frame ℝ) (hy : columns y = reflectColumns (columns x)) :
      third g (plane y) t = third g (plane x) t := by
    rw [third,third,h.regular.frame,h.regular.frame]
    exact congrArg (· / 3) (reflected_section (h.invariant t) (h.regular.chart_smooth t)
      (hv _ ht) hy)
  exact ⟨hf,fun _ he _ hx hz ↦ reflection_critical hf hr
    ((h.regular.divided hv).1.smooth.slice ht) hb he hx hz⟩

end Hopf.Ambient.Reduction.Auxiliary
