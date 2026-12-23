import Hopf.ProfileAngles
import Hopf.RemarkReflection

/-!
# Equatorial criticality from angular normal variations

The scalar vanishes along the reflection-fixed displacements. The normal variation
test controls its differential in the complementary directions at the angular frame.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- The angular generators span the plane at the center of the normal tube. -/
theorem angular_plane (z : Axes) : anchorPlane z = plane (angularFrame z.val z.property) := by
  obtain ⟨a, b, c, d, hu, hv, hd⟩ :=
    angular_basis (x := center z.val z.property) z.property.2.1 z.property.2.2
      (center_aligned z.property).1 (center_aligned z.property).2
  exact plane_eq_iff.mpr ⟨rfl, a, b, c, d, hd, hu, hv⟩

/-- Every anti-invariant displacement at a north angular frame has zero first variation. -/
def NormalTest (K : Plane → ℝ) : Prop :=
  ∀ (z : Axes), z.val.2 = eC → ∀ w : Columns, reflectColumns w = -w →
    ∀ G : Columns → ℝ, (∀ y : Frame ℝ, G (columns y) = K (plane y)) →
      HasDerivAt (fun s : ℝ ↦ G (displace (columns (angularFrame z.val z.property)) (s • w))) 0 0

private theorem split_differential {f : Columns → ℝ} (df : DifferentiableAt ℝ f 0)
    (hfix : ∀ᶠ w in 𝓝 (0 : Columns), reflectColumns w = w → f w = 0)
    (htest : ∀ w : Columns, reflectColumns w = -w →
      HasDerivAt (fun s : ℝ ↦ f (s • w)) 0 0) :
    HasFDerivAt f (0 : Columns →L[ℝ] ℝ) 0 := by
  let S := ContinuousLinearMap.id ℝ Columns + reflectColumns
  have zero : f ∘ S =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(S.continuous.tendsto' 0 0 S.map_zero).eventually hfix] with w hw
    apply hw
    change reflectColumns (w + reflectColumns w) = w + reflectColumns w
    rw [map_add, reflectColumns_twice, add_comm]
  have kill := (df.hasFDerivAt.comp_continuousLinearMap_of_eq S S.map_zero).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Columns)).congr_of_eventuallyEq zero)
  have flat : fderiv ℝ f 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    let v := w - reflectColumns w
    have anti : reflectColumns v = -v := by
      simp only [v, map_sub, reflectColumns_twice, neg_sub]
    have line : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hm := (df.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (zero_smul _ v).symm).unique
      (htest v anti)
    have hp := congrArg (fun A : Columns →L[ℝ] ℝ ↦ A w) kill
    change fderiv ℝ f 0 (w + reflectColumns w) = 0 at hp
    change fderiv ℝ f 0 (w - reflectColumns w) = 0 at hm
    rw [map_add] at hp
    rw [map_sub] at hm
    change fderiv ℝ f 0 w = 0
    linarith only [hp, hm]
  exact flat ▸ df.hasFDerivAt

variable {K : Plane → ℝ}

private theorem angular_differential (z : Axes) (hn : z.val.2 = eC)
    (he : Equatorial (plane (angularFrame z.val z.property)))
    (hfix : ∀ P : Plane, Equatorial P → K P = 0) (htest : NormalTest K)
    {G : Columns → ℝ} (hG : DifferentiableAt ℝ G (columns (angularFrame z.val z.property)))
    (hag : ∀ y : Frame ℝ, G (columns y) = K (plane y)) :
    HasFDerivAt (G ∘ displace (columns (angularFrame z.val z.property)))
      (0 : Columns →L[ℝ] ℝ) 0 := by
  let y := angularFrame z.val z.property
  have hd : ContDiffAt ℝ ∞ (displace (columns y)) 0 :=
    smooth_displace contDiffAt_const contDiffAt_id (center_usable y).1
  have hg : DifferentiableAt ℝ G (displace (columns y) 0) := by rwa [displace_zero]
  apply split_differential (hg.comp 0 (hd.differentiableAt (by simp))) _ (htest z hn · · G hag)
  have ok : ∀ᶠ w in 𝓝 (0 : Columns), usable (columns y) w :=
    (continuousAt_const.prodMk continuousAt_id).eventually (usable_near y)
  filter_upwards [ok] with w hw
  intro hf
  obtain ⟨v, hv⟩ := displace_frame (q := columns y) y.hp hw
  change G (displace (columns y) w) = 0
  rw [hv, hag]
  apply hfix
  apply (equatorial_iff v).mpr
  rw [← hv]
  exact fixed_displacement ((equatorial_iff y).mp he) (fixed_columns.mp hf)

private theorem calibrated_pullback {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Frame ℝ} {a : X} {y : Frame ℝ} (he : plane (F a) = plane y)
    (hF : DifferentiableAt ℝ (fun p ↦ columns (F p)) a)
    {G : Columns → ℝ} (hag : ∀ u : Frame ℝ, G (columns u) = K (plane u))
    (hd : HasFDerivAt (G ∘ displace (columns y)) (0 : Columns →L[ℝ] ℝ) 0) :
    HasFDerivAt (fun p ↦ K (plane (F p))) (0 : X →L[ℝ] ℝ) a := by
  obtain ⟨l, hl⟩ := exists_probe y
  have dom : plane (F a) ∈ domain l := he ▸ center_domain hl
  have hm := (plane_domain l (F a)).mp dom
  let C := normalize l ∘ fun p ↦ columns (F p)
  have centerEq : C a = columns y :=
    (coordinates_frame dom).symm.trans (he ▸ coordinates_center hl)
  have dn : DifferentiableAt ℝ (normalize l) (columns (F a)) :=
    (normalize_smooth hm).differentiableAt (by simp)
  have dC : DifferentiableAt ℝ C a := dn.comp a hF
  let W := fun p ↦ C p - columns y
  have ha : W a = 0 := sub_eq_zero.mpr centerEq
  have atW : HasFDerivAt (G ∘ displace (columns y)) (0 : Columns →L[ℝ] ℝ) (W a) := ha ▸ hd
  have dc := atW.comp a (dC.sub_const (columns y)).hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at dc
  apply dc.congr_of_eventuallyEq
  have nearMinor := ((minor_smooth l).continuous.continuousAt.comp hF.continuousAt).eventually_ne hm
  have ep : (F a).p = y.p := congrArg Plane.p he
  have hp : chartPatch y.p (F a).p := by rw [ep]; exact center_patch y.hp
  filter_upwards [nearMinor, hF.continuousAt.fst.eventually
    ((isOpen_chartPatch y.p).eventually_mem hp)] with p hm' hp'
  let u := normalizedFrame (F p) hm'
  have hu : plane u = plane (F p) := plane_eq_iff.mpr (normalized_same hm')
  change K (plane (F p)) = G (displace (columns y) (columns u - columns y))
  rw [displace_sub y u hp', hag, hu]

/-- At zero tilt the differential vanishes in all eight chart directions. -/
theorem critical_of_normal (K : Plane → ℝ) (hfix : ∀ P : Plane, Equatorial P → K P = 0)
    (hsm : ∀ y : Frame ℝ, ∃ G : Columns → ℝ, ContDiffAt ℝ ∞ G (columns y) ∧
      ∀ z : Frame ℝ, G (columns z) = K (plane z))
    (htest : NormalTest K)
    {b : ℝ} (hb : Window directions b) {e : OpenPartialHomeomorph Axes Four}
    (he : AxisChart e) {x : Four} (hx : x ∈ e.target) (hz : tiltSq (e.symm x).val = 0) :
    fderiv ℝ (fun p : Parameters ↦ K (project hb (locate e p))) (x,0) = 0 := by
  let F := fun p : Parameters ↦ normalFrame hb (locate e p)
  have hP : Equatorial (plane (F (x,0))) := by
    apply (equatorial_iff _).mpr
    change heightSq (localColumns hb e (x,0)) = 0
    rw [local_zero]
    exact anchor_height (e.symm x).property hz
  obtain ⟨z, hplane, hn⟩ := north_axis hP
  let y := angularFrame z.val z.property
  have hy : plane (F (x,0)) = plane y := hplane.symm.trans (angular_plane z)
  obtain ⟨G, hG, hag⟩ := hsm y
  have dF : DifferentiableAt ℝ (fun p ↦ columns (F p)) (x,0) :=
    (local_smooth directions_normal hb he hx).differentiableAt (by simp)
  have dG := angular_differential z hn (hy ▸ hP) hfix htest (hG.differentiableAt (by simp)) hag
  exact (calibrated_pullback hy dF hag dG).fderiv

end Hopf.Ambient.Reduction.Auxiliary
