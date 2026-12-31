module

public import GlobalResolutions.CEGenerators
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

/-!
# Independent symbols in the full direct sum of generator modules
-/

open DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

def linearPart : (⨁ i, E i) →ₗ[A] Split A E :=
  DirectSum.toModule A ℕ _ (symbol A E)

theorem linearPart_of (i) (x : E i) :
    linearPart A E (DirectSum.of E i x) = symbol A E i x :=
  DirectSum.toModule_lof A i x

theorem linearPart_injective : Function.Injective (linearPart A E) := by
  obtain ⟨p, hp, _⟩ := symbol_coordinates A E
  have coord (z : ⨁ i, E i) (i) : p (linearPart A E z) i = z i := by
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; rfl
    | of j x =>
      rw [linearPart_of, hp]
      by_cases e : i = j
      · subst i
        rw [Pi.single_eq_same, DirectSum.of_eq_same]
      · rw [Pi.single_eq_of_ne e, DirectSum.of_eq_of_ne _ _ _ e]
    | add u v hu hv => rw [map_add, map_add, Pi.add_apply, DirectSum.add_apply, hu, hv]
  intro x y h
  apply DirectSum.ext
  intro i
  rw [← coord x i, h, coord]

theorem empty_generators [∀ i, Subsingleton (E i)] :
    Function.RightInverse (constantTerm A E) (algebraMap A (Split A E)) := by
  intro z
  induction z using induction A E with
  | coeff a => exact congrArg (algebraMap A (Split A E)) ((constantTerm A E).commutes a)
  | gen i x =>
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  | add _ _ hu hv => rw [map_add, map_add, hu, hv]
  | mul _ _ hu hv => rw [map_mul, map_mul, hu, hv]

theorem zero_base [Subsingleton A] : Subsingleton (Split A E) :=
  subsingleton_of_zero_eq_one (by
    have h := congrArg (algebraMap A (Split A E)) (Subsingleton.elim (0 : A) 1)
    rwa [map_zero, map_one] at h)

end GlobalResolutions.Kernel.CE
