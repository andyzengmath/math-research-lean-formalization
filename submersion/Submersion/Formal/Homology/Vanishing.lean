module

public import Submersion.Formal.Homology.Resolution
public import Submersion.Formal.BaseFlat
public import Submersion.Formal.Quotient

/-!
# Tor vanishing for the uniform quotient and all formal coefficient modules

The action on the joint germs is the original projection map.
The annihilated module is arbitrary, with no finiteness condition.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

open CategoryTheory CategoryTheory.Limits

variable {d : ℕ} [NeZero d] (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- Corollary on formal coefficient modules, in every strictly positive degree. -/
theorem formal_tor (M : Type) [AddCommGroup M] [Module (Base d) M]
    (kill : ∀ a ∈ flatIdeal d, ∀ x : M, a • x = 0) (n : ℕ) :
    letI := (pointProjection (Coord d) P).toAlgebra
    IsZero (((Tor' (ModuleCat (Base d)) (n+1)).obj (ModuleCat.of (Base d) M)).obj
      (ModuleCat.of (Base d) (Joint d P))) := by
  let _ := (pointProjection (Coord d) P).toAlgebra
  have flat : (induced (flatIdeal d) (Joint d P)).Flat :=
    (quotient_faithfully_flat d P).flat
  exact tor_zero (I := flatIdeal d) common flat kill n

/-- The quotient by the base-flat ideal as coefficient module. -/
theorem quotient_tor (d : ℕ) [NeZero d] (n : ℕ) :
    letI := (pointProjection (Coord d) P).toAlgebra
    IsZero (((Tor' (ModuleCat (Base d)) (n+1)).obj
      (ModuleCat.of (Base d) (Base d ⧸ flatIdeal d))).obj (ModuleCat.of (Base d) (Joint d P))) := by
  refine formal_tor P _ ?_ n
  intro r hr x
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]

end Submersion.Formal.Homology
