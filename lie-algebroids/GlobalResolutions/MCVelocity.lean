module

public import GlobalResolutions.BarSimplexMap
public import GlobalResolutions.FrameSubdivision
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

/-!
# Tangent maps of closed simplices

We compute derivatives within the entire closed simplex. They depend only on
the restriction there, even at a vertex or after pullback to a proper face.
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {p q : ℕ} {N : Type*} {γ : ↥(ordered p) → N}

/-- Extend the simplex by its value at the first vertex. Derivatives are taken
within the simplex, where the following map agrees with the original map. -/
def onTimes (γ : ↥(ordered p) → N) (t : Times p) : N := by
  classical
  exact if ht : t ∈ ordered p then γ ⟨t, ht⟩ else γ ⟨0, ProjectiveFrame.origin_mem p⟩

@[simp]
theorem onTimes_apply (γ : ↥(ordered p) → N) (t : ordered p) : onTimes γ t.val = γ t := by
  rw [onTimes, dite_eq_left t.property]

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H}

/-- The tangent map in ordered simplex coordinates, including the boundary. -/
def velocity (I : ModelWithCorners ℝ F H) (γ : ↥(ordered p) → N) (t : ordered p) :
    Times p →L[ℝ] TangentSpace I (γ t) :=
  mfderivWithin 𝓘(ℝ, Times p) I (onTimes γ) (ordered p) t.val

/-- Replacing the extension by any representative gives the same derivative,
including at faces. -/
theorem velocity_eq_mfderivWithin (I : ModelWithCorners ℝ F H) (γ : ↥(ordered p) → N)
    {g : Times p → N} (hg : ∀ t : ordered p, g t.val = γ t) (t : ordered p) (v : Times p) :
    velocity I γ t v = mfderivWithin 𝓘(ℝ, Times p) I g (ordered p) t.val v := by
  have he : ∀ s ∈ ordered p, onTimes γ s = g s :=
    fun s hs => (onTimes_apply γ ⟨s, hs⟩).trans (hg ⟨s, hs⟩).symm
  have hc := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, Times p)) (I' := I) he t.property
  exact congrArg (fun L => L v) hc

/-- A differentiable representative near one simplex point computes its
velocity in every direction, even at corners. -/
theorem velocity_eq_mfderiv {t : ordered p} {g : Times p → N} {U : Set (Times p)}
    (ht : U ∈ 𝓝 t.val) (he : ∀ s : ordered p, s.val ∈ U → g s.val = γ s)
    (hg : MDifferentiableAt 𝓘(ℝ, Times p) I g t.val) (v : Times p) :
    velocity I γ t v = mfderiv 𝓘(ℝ, Times p) I g t.val v := by
  have h : onTimes γ =ᶠ[𝓝[ordered p] t.val] g := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ht] with s hs hsU
    exact (onTimes_apply γ ⟨s, hs⟩).trans (he ⟨s, hs⟩ hsU).symm
  have hc := h.mfderivWithin_eq_of_mem (I := 𝓘(ℝ, Times p)) (I' := I) t.property
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_ordered p t.val t.property).uniqueMDiffWithinAt hg]
    at hc
  exact congrArg (fun L => L v) hc

theorem velocity_dimension_zero (I : ModelWithCorners ℝ F H) (γ : ↥(ordered 0) → N)
    (t : ordered 0) : velocity I γ t = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [Subsingleton.elim v 0, map_zero, map_zero]

/-- The derivative of a pulled-back smooth function in each simplex direction. -/
theorem fderivWithin_apply_velocity
    (hγ : ContMDiffOn 𝓘(ℝ, Times p) I ∞ (onTimes γ) (ordered p))
    (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) {u : Times p → ℝ}
    (hu : ∀ t : ordered p, u t.val = f (γ t)) (t : ordered p) (v : Times p) :
    fderivWithin ℝ u (ordered p) t.val v =
      mfderiv I 𝓘(ℝ, ℝ) f (γ t) (velocity I γ t v) := by
  have he : EqOn u (f ∘ onTimes γ) (ordered p) :=
    fun s hs => (hu ⟨s, hs⟩).trans (congrArg f (onTimes_apply γ ⟨s, hs⟩).symm)
  have hd := hγ.mdifferentiableOn (by simp) t.val t.property
  have hf := f.contMDiff.mdifferentiable (by simp) (onTimes γ t.val)
  have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t.val hd.hasMFDerivWithinAt
  let L : Times p →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) f (onTimes γ t.val)).comp
    (mfderivWithin 𝓘(ℝ, Times p) I (onTimes γ) (ordered p) t.val)
  have hd' : HasFDerivWithinAt (f ∘ onTimes γ) L (ordered p) t.val := hc.hasFDerivWithinAt
  rw [fderivWithin_congr' he t.property,
    hd'.fderivWithin (uniqueDiffOn_ordered p t.val t.property)]
  have h := mfderiv_congr_point (I := I) (I' := 𝓘(ℝ, ℝ)) (f := f) (onTimes_apply γ t)
  exact congrArg (fun L => L (velocity I γ t v)) h

theorem contMDiffOn_simplex
    (hγ : ContMDiffOn 𝓘(ℝ, Times p) I ∞ (onTimes γ) (ordered p))
    (σ : SimplexMap p q) :
    ContMDiffOn 𝓘(ℝ, Times q) I ∞
      (onTimes (fun s : ordered q => γ ⟨σ.map s, σ.mapsTo_ordered s.property⟩)) (ordered q) := by
  refine (hγ.comp σ.contDiff.contMDiff.contMDiffOn σ.mapsTo_ordered).congr ?_
  intro s hs
  exact (onTimes_apply _ ⟨s, hs⟩).trans (onTimes_apply γ ⟨σ.map s, σ.mapsTo_ordered hs⟩).symm

/-- Affine simplex operators act on tangent vectors by their linear part. -/
theorem velocity_simplex
    (hγ : ContMDiffOn 𝓘(ℝ, Times p) I ∞ (onTimes γ) (ordered p))
    (σ : SimplexMap p q) (t : ordered q) (v : Times q) :
    velocity I (fun s : ordered q => γ ⟨σ.map s, σ.mapsTo_ordered s.property⟩) t v =
      velocity I γ ⟨σ.map t, σ.mapsTo_ordered t.property⟩ (σ.linear v) := by
  have hd := hγ.mdifferentiableOn (by simp) (σ.map t) (σ.mapsTo_ordered t.property)
  have hs : HasMFDerivWithinAt 𝓘(ℝ, Times q) 𝓘(ℝ, Times p) σ.map (ordered q) t.val σ.linear :=
    (σ.hasFDerivAt t.val).hasFDerivWithinAt.hasMFDerivWithinAt
  have hc := hd.hasMFDerivWithinAt.comp t.val hs σ.mapsTo_ordered
  have he (s : ordered q) : (onTimes γ ∘ σ.map) s.val =
      γ ⟨σ.map s, σ.mapsTo_ordered s.property⟩ :=
    onTimes_apply γ ⟨σ.map s, σ.mapsTo_ordered s.property⟩
  rw [velocity_eq_mfderivWithin I _ he,
    hc.mfderivWithin (uniqueDiffOn_ordered q t.val t.property).uniqueMDiffWithinAt]
  rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
