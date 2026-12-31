module

public import GlobalResolutions.FrameProjective
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

@[expose] public section

/-!
# Pullback of finite projective coefficients from a manifold

On a parameter chart, allow any domain with a locally extendible base
map. Extensions can vary along the simplex and across its faces.
-/

open Set
open scoped Manifold ContDiff

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]

/-- Compose with each smooth scalar on the base and glue the resulting
local extensions on the chart domain. -/
theorem extends_evaluation {T : Set E} {σ : E → N}
    (hσ : ∀ z ∈ T, ∃ (W : Set E) (g : E → N), IsOpen W ∧ z ∈ W ∧
      ContMDiffOn 𝓘(ℝ, E) I ∞ g W ∧ EqOn σ g (T ∩ W))
    (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    Extends T (fun z => ContMDiffMap.evalRingHom (σ z) f) := by
  apply glue_extensions
  intro z hz
  obtain ⟨W, g, ho, hm, hg, he⟩ := hσ z hz
  exact ⟨W, f ∘ g, ho, hm, contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn hg),
    fun _ h => congrArg f (he h)⟩

/-- For finitely many finite projective modules over the smooth functions
on N, a single chart neighborhood works over the entire simplex. -/
theorem smooth_local_coordinates {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ j, AddCommGroup (M j)] [∀ j, Module C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ (M j)]
    [∀ j, Module.Finite C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ (M j)]
    [∀ j, Module.Projective C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ (M j)]
    {p : ℕ} {S : Set E} {σ : E × Times p → N}
    (hσ : ∀ z ∈ S ×ˢ ordered p, ∃ (W : Set (E × Times p)) (g : E × Times p → N),
      IsOpen W ∧ z ∈ W ∧ ContMDiffOn 𝓘(ℝ, E × Times p) I ∞ g W ∧
      EqOn σ g ((S ×ˢ ordered p) ∩ W))
    {x : E} (hx : x ∈ S) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ j,
      CoordinatesOn (M j) ((S ∩ U) ×ˢ ordered p)
        (fun z => ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (R := ℝ) (σ z)) :=
  local_coordinates_family M (extends_evaluation hσ) hx

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
