module

public import Submersion.Formal.Homology.Cycles
public import Submersion.Tor

/-!
# The tensor of a projective resolution is exact in positive degrees

The first positive degree uses annihilation in the augmented
module. At the later degrees cancellation takes place in
projective modules.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  {I : Ideal R} (P : ProjectiveResolution (ModuleCat.of R M))

abbrev differential (n : ℕ) :=
  (P.complex.d (n+1) n).hom

abbrev augmentation : P.complex.X 0 →ₗ[R] M := (P.π.f 0).hom

theorem resolution_zero : Function.Exact (differential P 0) (augmentation P) :=
  LinearMap.exact_iff.mpr P.exact₀.moduleCat_range_eq_ker.symm

theorem resolution_exact (n : ℕ) :
    Function.Exact (differential P (n+1)) (differential P n) :=
  LinearMap.exact_iff.mpr (P.exact_succ n).moduleCat_range_eq_ker.symm

theorem scalar_step {r : R} (kill : ∀ x : M, r • x = 0) (n : ℕ) :
    ScalarStep r (differential P (n+1)) (differential P n) := by
  induction n with
  | zero =>
    exact advance (resolution_exact P 0) (resolution_zero P) (start (resolution_zero P) kill)
  | succ n ih => exact advance (resolution_exact P _) (resolution_exact P n) ih

variable [Algebra R S]

theorem resolution_tensor (h : Common (algebraMap R S) I) (flat : (induced I S).Flat)
    (kill : Killed I M) (n : ℕ) :
    Function.Exact ((differential P (n+1)).rTensor S) ((differential P n).rTensor S) := by
  have step := fun r hr ↦ scalar_step P (kill r hr) n
  cases n with
  | zero =>
    exact exact_step h flat (resolution_exact P 0) (resolution_zero P)
      (cancel_killed kill _) step
  | succ n =>
    exact exact_step h flat (resolution_exact P _) (resolution_exact P n)
      (cancel_flat _ _) step

/-- The derived functor in the first variable, as for the nonflatness witnesses. -/
theorem tor_zero (h : Common (algebraMap R S) I) (flat : (induced I S).Flat)
    (kill : Killed I M) (n : ℕ) :
    IsZero (((Tor' (ModuleCat R) (n+1)).obj (ModuleCat.of R M)).obj (ModuleCat.of R S)) := by
  let Q := projectiveResolution (ModuleCat.of R M)
  let F := (tensoringRight (ModuleCat R)).obj (ModuleCat.of R S)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  have ex : K.ExactAt (n+1) := by
    apply (K.exactAt_iff' (n+2) (n+1) n (by simp) (by simp)).mpr
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    exact (resolution_tensor Q h flat kill n).linearMap_ker_eq.symm
  exact ((K.exactAt_iff_isZero_homology _).mp ex).of_iso (Q.isoLeftDerivedObj F _)

end Submersion.Formal.Homology
