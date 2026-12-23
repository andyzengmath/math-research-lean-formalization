import Hopf.ProfileCoordinates
import Hopf.ProfileCritical

/-!
# Equatorial criticality from simultaneous reflection

The displacements at a fixed frame realize both a nearby frame and its reflection.
This transfers reflection invariance on planes to an identity of differentiable germs.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope
open Cheeger.Parametric

private theorem fixed_germ_critical {f : Columns → ℝ} (df : DifferentiableAt ℝ f 0)
    (hinv : (f ∘ reflectColumns) =ᶠ[𝓝 0] f)
    (hzero : ∀ᶠ w in 𝓝 (0 : Columns), reflectColumns w = w → f w = 0) :
    HasFDerivAt f (0 : Columns →L[ℝ] ℝ) 0 := by
  let S := ContinuousLinearMap.id ℝ Columns + reflectColumns
  have inv := (df.hasFDerivAt.comp_continuousLinearMap_of_eq reflectColumns
    (map_zero _)).unique (df.hasFDerivAt.congr_of_eventuallyEq hinv)
  have zero : f ∘ S =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(S.continuous.tendsto' 0 0 S.map_zero).eventually hzero] with w hw
    apply hw
    change reflectColumns (w + reflectColumns w) = w + reflectColumns w
    rw [map_add, reflectColumns_twice, add_comm]
  have kill := (df.hasFDerivAt.comp_continuousLinearMap_of_eq S S.map_zero).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Columns)).congr_of_eventuallyEq zero)
  have flat : fderiv ℝ f 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have i := congrArg (fun A : Columns →L[ℝ] ℝ ↦ A w) inv
    have k := congrArg (fun A : Columns →L[ℝ] ℝ ↦ A w) kill
    change fderiv ℝ f 0 (reflectColumns w) = fderiv ℝ f 0 w at i
    change fderiv ℝ f 0 (w + reflectColumns w) = 0 at k
    rw [map_add, i] at k
    change fderiv ℝ f 0 w = 0
    linarith only [k]
  exact flat ▸ df.hasFDerivAt

variable {K : Plane → ℝ}

private theorem displaced_germ_critical (x : Frame ℝ) (hx : Equatorial (plane x))
    (hfix : ∀ P : Plane, Equatorial P → K P = 0)
    (href : ∀ u v : Frame ℝ, columns v = reflectColumns (columns u) → K (plane v) = K (plane u))
    {G : Columns → ℝ} (hG : DifferentiableAt ℝ G (columns x))
    (hag : ∀ y : Frame ℝ, G (columns y) = K (plane y)) :
    HasFDerivAt (G ∘ displace (columns x)) (0 : Columns →L[ℝ] ℝ) 0 := by
  have height := (equatorial_iff x).mp hx
  have fixed := fixed_columns.mpr height
  have hd : ContDiffAt ℝ ∞ (displace (columns x)) 0 :=
    smooth_displace contDiffAt_const contDiffAt_id (center_usable x).1
  have ok : ∀ᶠ w in 𝓝 (0 : Columns), usable (columns x) w :=
    (continuousAt_const.prodMk continuousAt_id).eventually (usable_near x)
  apply fixed_germ_critical
  · have hg : DifferentiableAt ℝ G (displace (columns x) 0) := by rwa [displace_zero]
    exact hg.comp 0 (hd.differentiableAt (by simp))
  · filter_upwards [ok, (reflectColumns.continuous.tendsto' 0 0 (map_zero _)).eventually ok]
      with w hw hr
    obtain ⟨y, hy⟩ := displace_frame (q := columns x) x.hp hw
    obtain ⟨z, hz⟩ := displace_frame (q := columns x) x.hp hr
    change G (displace (columns x) (reflectColumns w)) = G (displace (columns x) w)
    rw [hy, hz, hag, hag]
    apply href
    rw [← hz, ← hy, ← reflect_displace, fixed]
  · filter_upwards [ok] with w hw
    intro he
    obtain ⟨y, hy⟩ := displace_frame (q := columns x) x.hp hw
    change G (displace (columns x) w) = 0
    rw [hy, hag]
    apply hfix
    apply (equatorial_iff y).mpr
    rw [← hy]
    exact fixed_displacement height (fixed_columns.mp he)

/-- A differentiable family of actual frames through an equatorial plane has zero
curvature differential whenever the scalar vanishes on the equator and respects reflection. -/
theorem reflection_critical_frame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hfix : ∀ P : Plane, Equatorial P → K P = 0)
    (href : ∀ u v : Frame ℝ, columns v = reflectColumns (columns u) → K (plane v) = K (plane u))
    {F : X → Frame ℝ} {a : X} (he : Equatorial (plane (F a)))
    (hF : DifferentiableAt ℝ (fun p ↦ columns (F p)) a)
    (hsm : ∃ G : Columns → ℝ, DifferentiableAt ℝ G (columns (F a)) ∧
      ∀ y : Frame ℝ, G (columns y) = K (plane y)) :
    HasFDerivAt (fun p ↦ K (plane (F p))) (0 : X →L[ℝ] ℝ) a := by
  obtain ⟨G, hG, hag⟩ := hsm
  have dh := displaced_germ_critical (F a) he hfix href hG hag
  let W := fun p ↦ columns (F p) - columns (F a)
  have da : W a = 0 := sub_self _
  have dw : DifferentiableAt ℝ W a := hF.sub_const _
  have atW : HasFDerivAt (G ∘ displace (columns (F a))) (0 : Columns →L[ℝ] ℝ) (W a) := by
    rwa [da]
  have dc := atW.comp a dw.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at dc
  apply dc.congr_of_eventuallyEq
  have hp : ContinuousAt (fun p ↦ (F p).p) a := hF.continuousAt.fst
  filter_upwards [hp.eventually ((isOpen_chartPatch (F a).p).eventually_mem
    (center_patch (F a).hp))] with p hpatch
  change K (plane (F p)) = G (displace (columns (F a)) (columns (F p) - columns (F a)))
  rw [displace_sub _ _ hpatch, hag]

/-- At zero tilt, all axis and normal derivatives of the scalar in the tube chart vanish. -/
theorem reflection_critical (hfix : ∀ P : Plane, Equatorial P → K P = 0)
    (href : ∀ u v : Frame ℝ, columns v = reflectColumns (columns u) → K (plane v) = K (plane u))
    (hsm : ∀ y : Frame ℝ, ∃ G : Columns → ℝ, ContDiffAt ℝ ∞ G (columns y) ∧
      ∀ z : Frame ℝ, G (columns z) = K (plane z))
    {b : ℝ} (hb : Window directions b) {e : OpenPartialHomeomorph Axes Four}
    (he : AxisChart e) {x : Four} (hx : x ∈ e.target) (hz : tiltSq (e.symm x).val = 0) :
    fderiv ℝ (fun p : Parameters ↦ K (project hb (locate e p))) (x,0) = 0 := by
  let F := fun p : Parameters ↦ normalFrame hb (locate e p)
  apply HasFDerivAt.fderiv
  apply reflection_critical_frame (F := F) hfix href
  · apply (equatorial_iff _).mpr
    change heightSq (localColumns hb e (x,0)) = 0
    rw [local_zero]
    exact anchor_height (e.symm x).property hz
  · exact (local_smooth directions_normal hb he hx).differentiableAt (by simp)
  · obtain ⟨G, hG, hag⟩ := hsm (F (x,0))
    exact ⟨G, hG.differentiableAt (by simp), hag⟩

end Hopf.Ambient.Reduction
