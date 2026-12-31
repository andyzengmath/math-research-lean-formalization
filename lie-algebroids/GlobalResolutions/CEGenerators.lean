module

public import GlobalResolutions.CEUniversal
public import GlobalResolutions.CESquareTest
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

/-!
# Coefficients and individual positive generators embed

The constant projection detects coefficients. A simultaneous square-zero
evaluation detects the letters of every generating module, with no choice
of a basis.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

/-- The augmentation kills all positive symbols. -/
def constantTerm : Split A E →ₐ[A] A :=
  lift A E (fun _ => 0) (by
    intro i j x y
    rw [LinearMap.zero_apply, LinearMap.zero_apply, zero_mul, zsmul_eq_mul, mul_zero])

@[simp] theorem constantTerm_symbol (i) (x : E i) :
    constantTerm A E (symbol A E i x) = 0 := by
  exact lift_symbol A E (T := A) (fun _ => 0) _ i x

theorem coeff_injective : Function.Injective (algebraMap A (Split A E)) := by
  have h : Function.LeftInverse (constantTerm A E) (algebraMap A (Split A E)) :=
    fun a => (constantTerm A E).commutes a
  exact h.injective

/-- One linear projection detects every generator in its own coordinate. -/
theorem symbol_coordinates :
    ∃ p : Split A E →ₗ[A] (∀ i, E i),
      (∀ i x, p (symbol A E i x) = Pi.single i x) ∧
        ∀ i x j y, p (symbol A E i x * symbol A E j y) = 0 := by
  obtain ⟨T, ring, alg, f, p, hp, hz⟩ := squareTest_coordinates A E
  have hs : Signed A E f := by
    intro i j x y
    rw [hz, hz, zsmul_eq_mul, mul_zero]
  refine ⟨p.comp (lift A E f hs).toLinearMap, ?_, ?_⟩
  · intro i x
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, lift_symbol, hp]
  · intro i x j y
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, lift_symbol,
      lift_symbol, hz, map_zero]

theorem symbol_injective (i) : Function.Injective (symbol A E i) := by
  obtain ⟨p, hp, _⟩ := symbol_coordinates A E
  intro x y h
  apply Pi.single_injective (M := E) i
  rw [← hp, ← hp, h]

end GlobalResolutions.Kernel.CE
