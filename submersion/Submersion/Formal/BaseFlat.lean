module

public import Submersion.Formal.Ideal

/-!
# The base-flat ideal and its ordinary tensor product
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

variable (d : ℕ) [NeZero d]

theorem base_flat : Module.Flat (Base d) (flatIdeal d) :=
  Common.flat (φ := pointProjection (Coord d) ℝ) common

theorem idempotent : flatIdeal d * flatIdeal d = flatIdeal d :=
  Common.idempotent (φ := pointProjection (Coord d) ℝ) common

theorem not_pure : ¬ (flatIdeal d).Pure := by
  apply Common.not_pure (φ := pointProjection (Coord d) ℝ) common
  rw [flatIdeal, RingHom.mem_ker, map_one]
  exact one_ne_zero

theorem multiply_injective (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    letI := (pointProjection (Coord d) P).toAlgebra
    Function.Injective (multiply (pointProjection _ P) (flatIdeal d)) :=
  Common.injective common

end Submersion.Formal
