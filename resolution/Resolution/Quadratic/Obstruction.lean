module

public import Resolution.Perfection.Bundles
public import Resolution.Quadratic.Corank

/-!
# The family of corank two has no resolution

Let `𝓕` be the module of the forms `x² + a(s) y²` on `ℝ³`, where `a` vanishes exactly for `s ≤ 0`.
On no neighborhood of a point `(0, (0, 0, z))` does `𝓕` have a geometric resolution by vector
bundles of finite rank, not even one of infinite length (Proposition 9.6 of the paper). The first
two terms of such a resolution would give a finite presentation of the stalk at the point.
-/

@[expose] public section

noncomputable section

open Bundle Filter Topology TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

/-- **No geometric resolution** (Proposition 9.6). Let the smooth function `a` vanish exactly for
`s ≤ 0`. On no open set `U` that contains a point `(0, (0, 0, z))` does the module of the forms
`x² + a(s) y²` on `ℝ³` have a geometric resolution by smooth vector bundles of finite rank, not even
one of infinite length. -/
theorem degenerateForm_not_isGeometricResolution {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ≤ 0) {z : ℝ} {U : Opens (ℝ × Coord 3)}
    (hU : ((0 : ℝ), (![0, 0, z] : Coord 3)) ∈ U)
    (W : ℕ → Type) [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [∀ i, FiniteDimensional ℝ (W i)] {B : ℕ → U → Type}
    [∀ i, TopologicalSpace (TotalSpace (W i) (B i))] [∀ i x, AddCommGroup (B i x)]
    [∀ i x, Module ℝ (B i x)] [∀ i x, TopologicalSpace (B i x)] [∀ i, FiberBundle (W i) (B i)]
    [∀ i, VectorBundle ℝ (W i) (B i)]
    [∀ i, ContMDiffVectorBundle ∞ (W i) (B i) 𝓘(ℝ, ℝ × Coord 3)]
    (ρ : ∀ x : U, B 0 x →ₗ[ℝ] ℝ × Coord 3) (d : ∀ (i : ℕ) (x : U), B (i + 1) x →ₗ[ℝ] B i x) :
    ¬ IsGeometricResolution (U := U) W (quadraticModule (degenerateForm a)) ρ d :=
  fun h ↦ degenerateForm_not_finitePresentation_stalk ha z (h.finitePresentation ⟨_, hU⟩)

end Resolution
