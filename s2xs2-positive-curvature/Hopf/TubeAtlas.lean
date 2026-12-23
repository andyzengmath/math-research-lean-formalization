import Hopf.TubeBasic

/-!
# Functions and sections in a finite-rank normal bundle

The fibers can depend on the base point. Smoothness is tested in all supplied
orthonormal trivializations, and the section has a single value in each fiber.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

abbrev Family {Z : Type} (E : Z → Type) := (z : Z) → ℝ → E z → ℝ

abbrev Section {Z : Type} (E : Z → Type) := (z : Z) → ℝ → E z

/-- A base chart and a linear isometry to each fiber. Only the values over
the source of the base chart enter the local assertions. -/
structure BundleChart (B V : Type) {Z : Type} [TopologicalSpace Z]
    [NormedAddCommGroup B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Z → Type) [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)] where
  base : OpenPartialHomeomorph Z B
  frame : ∀ z, V ≃ₗᵢ[ℝ] E z

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]

namespace BundleChart

variable (c : BundleChart B V E)

def value (F : Family E) (q : (B × ℝ) × V) : ℝ :=
  F (c.base.symm q.1.1) q.1.2 (c.frame (c.base.symm q.1.1) q.2)

def motion (s : Section E) (p : B × ℝ) : V :=
  (c.frame (c.base.symm p.1)).symm (s (c.base.symm p.1) p.2)

def patch (Ω : ∀ z, Set (ℝ × E z)) : Set ((B × ℝ) × V) :=
  {q | q.1.1 ∈ c.base.target ∧
    (q.1.2, c.frame (c.base.symm q.1.1) q.2) ∈ Ω (c.base.symm q.1.1)}

theorem value_motion (F : Family E) (s : Section E) (p : B × ℝ) :
    c.value F (p, c.motion s p) = F (c.base.symm p.1) p.2 (s (c.base.symm p.1) p.2) := by
  simp [value, motion]

end BundleChart

/-- The input is the family already expressed in the chosen tube. The domain
may be an arbitrary open neighborhood of the zero section. -/
structure TubeData (B V : Type) {Z : Type} [TopologicalSpace Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Z → Type) [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
    (F : Family E) where
  charts : Set (BundleChart B V E)
  cover : ∀ z : Z, ∃ c ∈ charts, z ∈ c.base.source
  domain : ∀ z, Set (ℝ × E z)
  center : ∀ z, (0,0) ∈ domain z
  isOpen : ∀ c ∈ charts, IsOpen (c.patch domain)
  smooth : ∀ c ∈ charts, ∀ q ∈ c.patch domain, ContDiffAt ℝ ∞ (c.value F) q
  zero : ∀ z, F z 0 0 = 0
  nonneg : ∀ z w, (0,w) ∈ domain z → 0 ≤ F z 0 w
  positive : ∀ z, PosHess (F z 0) 0

variable [NormedSpace ℝ B] {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}

theorem TubeData.patch_center (A : TubeData B V E F) {x : B} (hx : x ∈ c.base.target) :
    ((x,0),0) ∈ c.patch A.domain := by
  exact ⟨hx,by simpa using A.center (c.base.symm x)⟩

theorem TubeData.smooth_near (hc : c ∈ A.charts) {x : B} (hx : x ∈ c.base.target) :
    SmoothNear (c.value F) ((x,0),0) :=
  ((A.isOpen c hc).eventually_mem (A.patch_center hx)).mono (A.smooth c hc)

theorem TubeData.chart_min (hc : c ∈ A.charts) {x : B} (hx : x ∈ c.base.target) :
    IsLocalMin (fun w ↦ c.value F ((x,0),w)) 0 := by
  have h : ContinuousAt (fun w : V ↦ ((x,(0 : ℝ)),w)) 0 := by fun_prop
  filter_upwards [h.eventually ((A.isOpen c hc).eventually_mem (A.patch_center hx))] with w hw
  simpa [BundleChart.value, A.zero] using
    A.nonneg (c.base.symm x) (c.frame (c.base.symm x) w) hw.2

end Hopf.Tube
