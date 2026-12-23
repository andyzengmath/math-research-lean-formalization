import Hopf.RotationJets
import Hopf.SurfaceDiff

/-!
# Frame and shear derivatives of the curvature

The horizontal variable follows an ambient curve of columns and the vertical variable shears
them. At a zero-height frame, a local realization by genuine frames suffices for stationarity.
-/

noncomputable section
open Filter
open scoped Topology ContDiff

namespace Hopf.Ambient.Surface

open Cheeger Deformation

/-- Vary the columns along `X` and shear them at fixed deformation time `t`. -/
def shearedSurface (t : ℝ) (X : ℝ → Columns) (q : Param) : ℝ := sheared t q.2 (X q.1)

private theorem sliceU {f : Param → ℝ} {s r : ℝ} (hf : DifferentiableAt ℝ f (s, r)) :
    d eU f (s, r) = deriv (fun u ↦ f (u, r)) s :=
  (hf.hasFDerivAt.comp s (hasFDerivAt_prodMk_left s r)).hasDerivAt.deriv.symm

private theorem sliceV {f : Param → ℝ} {s r : ℝ} (hf : DifferentiableAt ℝ f (s, r)) :
    d eV f (s, r) = deriv (fun v ↦ f (s, v)) r :=
  (hf.hasFDerivAt.comp r (hasFDerivAt_prodMk_right s r)).hasDerivAt.deriv.symm

variable {z : Frame ℝ} {t : ℝ} {X : ℝ → Columns}

/-- Joint smoothness at the normalized initial frame. -/
theorem shearedSurface_smooth (hn : columns z ∈ normalFrames) (ht : Admissible t 0)
    (hX : ContDiffAt ℝ ∞ X 0) (hx : X 0 = columns z) :
    ContDiffAt ℝ ∞ (shearedSurface t X) 0 := by
  have hs := smooth_sheared_at ht _ hn
  rw [← hx] at hs
  exact hs.comp (0 : Param) (f := fun q : Param ↦ ((t, q.2), X q.1))
    ((contDiffAt_const.prodMk contDiffAt_snd).prodMk
      (hX.comp (0 : Param) (f := Prod.fst) contDiffAt_fst))

/-- Differentiate once in the shear variable to obtain the linear coefficient. -/
theorem shearedSurface_linear (hn : columns z ∈ normalFrames) (ht : Admissible t 0)
    (hX : ContDiffAt ℝ ∞ X 0) (hx : X 0 = columns z) :
    d eV (shearedSurface t X) 0 = linearValue t (columns z) := by
  have hs := shearedSurface_smooth hn ht hX hx
  rw [← hx]
  exact sliceV (s := 0) (r := 0) (hs.differentiableAt (by simp))

/-- Follow the derivative in the shear variable along the given height velocity. -/
theorem shearedSurface_mixed (hn : columns z ∈ normalFrames) (ht : Admissible t 0)
    (hX : ContDiffAt ℝ ∞ X 0) (hx : X 0 = columns z) {h : E}
    (hv : deriv X 0 = liftHeights h) :
    d eU (d eV (shearedSurface t X)) 0 = verticalSlope z h t := by
  let f := shearedSurface t X
  have hs : ContDiffAt ℝ ∞ f 0 := shearedSurface_smooth hn ht hX hx
  have near := (hs.of_le (m := 1) (by simp)).eventually (by simp)
  have axis : ContinuousAt (fun u : ℝ ↦ (u, (0 : ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have he : (fun u ↦ d eV f (u, 0)) =ᶠ[𝓝 0] (linearValue t ∘ X) := by
    filter_upwards [axis.eventually near] with u hu
    exact sliceV hu.differentiableAt_one
  have hd := (linear_smooth_at ht z).differentiableAt (by simp)
  have k := fderiv_comp_deriv_of_eq (l := linearValue t) 0 hd
    (hX.differentiableAt (by simp)) hx.symm
  change d eU (d eV f) (0, 0) = fderiv ℝ (linearValue t) (columns z) (liftHeights h)
  rw [sliceU ((smooth_d hs eV).differentiableAt (by simp)), he.deriv_eq, k, hx, hv]

/-- The second shear derivative divided by two is the quadratic coefficient. -/
theorem shearedSurface_quadratic (hn : columns z ∈ normalFrames) (ht : Admissible t 0)
    (hX : ContDiffAt ℝ ∞ X 0) (hx : X 0 = columns z) :
    d eV (d eV (shearedSurface t X)) 0 / 2 = quadraticValue t (columns z) := by
  let f := shearedSurface t X
  have hs : ContDiffAt ℝ ∞ f 0 := shearedSurface_smooth hn ht hX hx
  have near := (hs.of_le (m := 1) (by simp)).eventually (by simp)
  have axis : ContinuousAt (fun v : ℝ ↦ ((0 : ℝ), v)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have he : (fun v ↦ d eV f (0, v)) =ᶠ[𝓝 0] deriv (fun v ↦ sheared t v (X 0)) := by
    filter_upwards [axis.eventually near] with v hv
    exact sliceV hv.differentiableAt_one
  change d eV (d eV f) (0, 0) / 2 = _
  rw [sliceV ((smooth_d hs eV).differentiableAt (by simp)), he.deriv_eq, hx]
  rfl

/-- One two-sided time neighborhood gives stationarity for every locally realized frame curve
through a normalized zero-height frame. -/
theorem shearedSurface_stationary :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ {z : Frame ℝ}, columns z ∈ normalFrames → heightSq (columns z) = 0 →
      ∀ {X : ℝ → Columns}, ContDiffAt ℝ ∞ X 0 → X 0 = columns z →
      (∀ᶠ s in 𝓝 0, ∃ y : Frame ℝ, columns y = X s) →
      shearedSurface t X 0 = 0 ∧ d eU (shearedSurface t X) 0 = 0 ∧
        d eV (shearedSurface t X) 0 = 0 := by
  obtain ⟨δ, hδ, deform⟩ := first_deformation
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ, equatorial_linear] with t small lin
  obtain ⟨ht, bound⟩ := deform t (by simpa [Metric.mem_ball] using small)
  intro z hn hz X hX hx frames
  have zero : sec t 0 z = 0 := (bound z).2.2.mpr (Or.inr ((heightSq_zero _).mp hz))
  have value : shearedSurface t X 0 = 0 := by
    change sheared t 0 (X 0) = 0
    rw [hx, ← show curve t z 0 = sheared t 0 (columns z) from rfl, curve_zero, zero, mul_zero]
  have minimum : IsLocalMin (fun u : ℝ ↦ shearedSurface t X (u, 0)) 0 := by
    filter_upwards [frames] with u ⟨y, hy⟩
    change shearedSurface t X 0 ≤ sheared t 0 (X u)
    rw [value, ← hy, ← show curve t y 0 = sheared t 0 (columns y) from rfl, curve_zero]
    exact mul_nonneg (by norm_num) (bound y).2.1
  have hs := shearedSurface_smooth hn ht hX hx
  exact ⟨value, (sliceU (s := 0) (r := 0) (hs.differentiableAt (by simp))).trans
    minimum.deriv_eq_zero, (shearedSurface_linear hn ht hX hx).trans (lin z hz)⟩

end Hopf.Ambient.Surface
