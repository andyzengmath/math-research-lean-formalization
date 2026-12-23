import Hopf.NormalForm
import Hopf.EquatorialCriterion
import Hopf.Parity

/-!
# The linear shear coefficient on all equatorial frames

The shear commutes with arbitrary changes of the two generators.
Equatorial parity therefore gives a zero first coefficient along
every curve of equatorial frames. Its spatial differential on actual
frame velocities depends only on the six heights.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sectionValue sec heightSq

theorem sheared_basis (t r : ℝ) {p : E} (hp : unitSphereProduct p) (u v : E)
    (a b c d : ℝ) (h : a*d - b*c ≠ 0) :
    sheared t r (p,a • u + b • v,c • u + d • v) = sheared t r (p,u,v) := by
  have comb (a b : ℝ) :
      shear p r (a • u + b • v) = a • shear p r u + b • shear p r v :=
    shear_combination p r a b u v
  simp only [sheared, comb, sectionValue_basis t r hp _ _ a b c d h]

theorem curve_equator_basis {z : Frame ℝ} (hz : heightSq (columns z) = 0) (t : ℝ) :
    ∃ hs : zs z.p = 0, ∃ ht : zt z.p = 0,
      curve t z = curve t (equatorFrame z.p z.hp hs ht) := by
  obtain ⟨p,u,v⟩ := (heightSq_zero _).mp hz
  refine ⟨p.1, p.2, ?_⟩
  have hc : dot (eC : Vec) eC = 1 := by norm_num [dot, eC]
  obtain ⟨a,b,c,d,hu,hv,h⟩ := angular_basis (x := z) hc p u v
  funext r
  unfold curve
  rw [hu, hv, sheared_basis t r z.hp _ _ _ _ _ _ h]
  rfl

theorem equatorial_linear :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : Frame ℝ, heightSq (columns z) = 0 →
      linearValue t (columns z) = 0 := by
  obtain ⟨δ,hd,h⟩ := admissible_box
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
  intro z hz
  obtain ⟨hs,hv,e⟩ := curve_equator_basis hz t
  change deriv (curve t z) 0 = 0
  rw [e]
  exact equator_firstCoeff hd (fun r hr ↦ h t r (by simpa [Metric.mem_ball] using ht) hr)
    z.p z.hp hs hv

/-- Smoothness in the frame variable also holds for unnormalized generators. -/
theorem linear_smooth_at {t : ℝ} (ht : Admissible t 0) (z : Frame ℝ) :
    ContDiffAt ℝ ∞ (linearValue t) (columns z) := by
  let f := fun p : (ℝ × ℝ) × Columns ↦ sheared p.1.1 p.1.2 p.2
  have hi : Independent (shear z.p 0 z.u) (shear z.p 0 z.v) := by
    rw [shear_zero_param, shear_zero_param]
    exact z.independent
  have h : ContDiffAt ℝ ∞ f ((t,0),columns z) :=
    contDiffAt_const.mul
      (smooth_sectionValue contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst
        (smooth_shear contDiffAt_snd.fst contDiffAt_fst.snd contDiffAt_snd.snd.fst)
        (smooth_shear contDiffAt_snd.fst contDiffAt_fst.snd contDiffAt_snd.snd.snd)
        ht z.hp hi)
  exact (smooth_rDeriv h).comp (columns z) (f := fun q ↦ ((t,0),q))
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The scalar spatial differential of the linear coefficient along an ambient vector. -/
def shearSlope (z : Frame ℝ) (w : Columns) (t : ℝ) : ℝ :=
  fderiv ℝ (linearValue t) (columns z) w

theorem shearSlope_equator {z : Frame ℝ} {w : Columns} (hw : equatorVelocity z w) :
    shearSlope z w =ᶠ[𝓝 0] fun _ ↦ 0 := by
  obtain ⟨x,hx,rfl,rfl,h⟩ := hw
  obtain ⟨d,hd,A⟩ := admissible_box
  filter_upwards [equatorial_linear, Metric.ball_mem_nhds (0 : ℝ) hd] with t ht small
  have ha := A t 0 (by simpa [Metric.mem_ball] using small) (by rwa [abs_zero])
  have f := ((linear_smooth_at ha (x 0)).differentiableAt (by simp)).hasFDerivAt
  have g := (((columns_smooth_iff x).mpr hx).differentiableAt (by simp)).hasDerivAt
  have k := f.comp_hasDerivAt 0 g
  have e : linearValue t ∘ (fun s ↦ columns (x s)) = fun _ ↦ 0 := funext (fun s ↦ ht _ (h s))
  rw [e] at k
  exact k.unique (hasDerivAt_const _ _)

private theorem remove_heights {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    {w : Columns} (hw : w ∈ frameSpace z) :
    equatorVelocity z (w - liftHeights (heights w)) := by
  rw [equatorVelocity_iff hz, ← heights_zero, map_sub, heights_lift, sub_self]
  exact ⟨(frameSpace z).sub_mem hw (lift_in_frame hz _), rfl⟩

theorem shearSlope_heights {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    {w : Columns} (hw : w ∈ frameSpace z) :
    shearSlope z w =ᶠ[𝓝 0] shearSlope z (liftHeights (heights w)) := by
  filter_upwards [shearSlope_equator (remove_heights hz hw)] with t e
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans e)

theorem lift_in_torus {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    {w : Columns} (hw : w ∈ torusSpace z) :
    liftHeights (heights w) ∈ torusSpace z := by
  have flat (x : Frame ℝ) (h : heightSq (columns x) = 0) : OnTorus x :=
    ⟨eC, by norm_num [dot, eC], (heightSq_zero _).mp h⟩
  have ht := flat z hz
  have fw := (torus_codimension_four ht).1 hw
  obtain ⟨x,hx,h,e,hf⟩ := remove_heights hz fw
  have hsub := (mem_torusSpace ht _).mpr ⟨x,hx,h,e,fun s ↦ flat _ (hf s)⟩
  simpa using (torusSpace z).sub_mem hw hsub

end Hopf.Ambient.Deformation
