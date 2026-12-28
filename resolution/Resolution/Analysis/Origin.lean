module

public import Resolution.Analysis.Correction
public import Resolution.Analysis.Primitive

/-!
# Exactness on germs at the zero section

For a fibrewise exact pair of homogeneous matrices with smooth coefficients, exactness on germs
away from the zero section, stable under one passive parameter, implies exactness on germs at the
zero section.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace Set
open scoped ContDiff Matrix
open Submersion.Division (FlatAlong)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c a b e : ℕ} {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-- Exactness on germs away from the zero section extends across it. -/
theorem exactNear_zero {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : ∀ s : V, Function.Exact (N.map (fibre s)).mulVec (M.map (fibre s)).mulVec)
    (hr : HReal w₂ N) (s₀ : V)
    (off : ∀ y : Coord c, y ≠ 0 →
      ExactNear (fun x : (E × Coord c) × ℝ ↦ valueMatrix M x.1) (fun x ↦ valueMatrix N x.1)
        (((s₀ : E), y), 0)) :
    ExactNear (valueMatrix M) (valueMatrix N) ((s₀ : E), 0) := by
  intro z hz cycle
  obtain ⟨w, z', hw, hz', flat, cycle', eq⟩ := exists_flat_correction hM hN ex hr s₀ hz cycle
  obtain ⟨w', hw', eq'⟩ := exists_flat_primitive hM hN s₀ off hz' flat cycle'
  refine ⟨fun x ↦ w x + w' x, hw.add hw', ?_⟩
  filter_upwards [eq, eq'] with x h h'
  rw [Matrix.mulVec_add, h', h]

end Resolution
