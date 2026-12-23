import Hopf.ProfileCoordinates

/-!
# Derivative of the normal coordinates at the zero section
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

variable {L : Lifts} {b : ℝ} {e : OpenPartialHomeomorph Axes Four} {x : Four}

def baseLine (e : OpenPartialHomeomorph Axes Four) (x a : Four) (s : ℝ) : Anchor :=
  (e.symm (x + s • a)).val

theorem baseLine_zero (e : OpenPartialHomeomorph Axes Four) (x a : Four) :
    baseLine e x a 0 = (e.symm x).val := by simp [baseLine]

theorem baseLine_anchors (e : OpenPartialHomeomorph Axes Four) (x a : Four) :
    ∀ᶠ s in 𝓝 (0 : ℝ), baseLine e x a s ∈ anchors :=
  Eventually.of_forall fun _ ↦ Subtype.property _

theorem baseLine_smooth (he : AxisChart e) (hx : x ∈ e.target) (a : Four) :
    ContDiffAt ℝ ∞ (baseLine e x a) 0 := by
  let c := fun s : ℝ ↦ x + s • a
  have hs : ContDiffAt ℝ ∞ (fun y ↦ (e.symm y).val) (c 0) := by
    simpa [c] using he.1 x hx
  exact hs.comp 0 (show ContDiffAt ℝ ∞ c 0 by unfold c; fun_prop)

theorem baseLine_injective (he : AxisChart e) (hx : x ∈ e.target)
    {a : Four} (ha : deriv (baseLine e x a) 0 = 0) : a = 0 := by
  obtain ⟨u,hu,hu'⟩ := he.2 _ (e.map_target hx)
  have hv := ((baseLine_smooth he hx a).differentiableAt (by simp)).hasDerivAt
  rw [ha] at hv
  have hd := (hu.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hw := hd.comp_hasDerivAt_of_eq 0 hv (baseLine_zero e x a).symm
  rw [map_zero] at hw
  have hc : HasDerivAt (fun s : ℝ ↦ x + s • a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add x
  have ht : x + (0 : ℝ) • a ∈ e.target := by simpa using hx
  have eq : u ∘ baseLine e x a =ᶠ[𝓝 (0 : ℝ)] fun s ↦ x + s • a := by
    filter_upwards [hc.continuousAt.eventually (e.open_target.eventually_mem ht)] with s hs
    exact (hu' _).symm.trans (e.right_inv hs)
  exact hc.unique (hw.congr_of_eventuallyEq eq.symm)

theorem local_derivative (h : NormalDirections L) (hb : Window L b)
    (he : AxisChart e) (hx : x ∈ e.target) (v : Parameters) :
    fderiv ℝ (localColumns hb e) (x,0) v =
      deriv (origin ∘ baseLine e x v.1) 0 + L (e.symm x).val v.2 := by
  let z := e.symm x
  let D := fderiv ℝ (localColumns hb e) (x,0)
  have hd := ((local_smooth h hb he hx).differentiableAt (by simp)).hasFDerivAt
  have line (a : Four) : HasDerivAt (fun s : ℝ ↦ s • a) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have base : D (v.1,0) = deriv (origin ∘ baseLine e x v.1) 0 := by
    have p : HasDerivAt (fun s : ℝ ↦ (x + s • v.1, (0 : Four))) (v.1,0) 0 :=
      ((line v.1).const_add x).prodMk (hasDerivAt_const (0 : ℝ) (0 : Four))
    have g := hd.comp_hasDerivAt_of_eq 0 p (by simp)
    have eq : (origin ∘ baseLine e x v.1) = fun s ↦ localColumns hb e (x+s • v.1,0) :=
      funext fun _ ↦ (local_zero hb _ _).symm
    rw [eq]
    exact g.deriv.symm
  have vert : D (0,v.2) = L z.val v.2 := by
    have p : HasDerivAt (fun s : ℝ ↦ (x, s • v.2)) (0,v.2) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (line v.2)
    have g := hd.comp_hasDerivAt_of_eq 0 p (by simp)
    have hd' : ContDiffAt ℝ ∞ (displace (origin z.val)) 0 :=
      smooth_displace contDiffAt_const contDiffAt_id (origin_usable z.property).1
    have d := (L z.val).hasFDerivAt.comp_hasDerivAt 0 (line v.2)
    have t := (hd'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)
    have mem := (h.transverse z.val z.property).tangent v.2
    have fixed := displace_velocity mem
    rw [center_columns] at fixed
    rw [fixed] at t
    have ht : ‖(0 : ℝ) • v.2‖ < b := by simpa using hb.size
    apply g.unique
    apply t.congr_of_eventuallyEq
    filter_upwards [(line v.2).continuousAt.norm.eventually_lt continuousAt_const ht] with s hs
    exact frame_eq hb (p := (z,s • v.2)) hs
  change D v = _
  have e' : v = (v.1,0) + (0,v.2) := by simp
  exact (congrArg D e').trans ((map_add D _ _).trans (congrArg₂ (· + ·) base vert))

end Hopf.Ambient.Reduction
