module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Square-zero tests for a family of modules

The module of all coordinates gives a single target for the generator inclusions.
A linear projection recovers all coordinates and all products of two generators vanish.
-/

namespace GlobalResolutions.Kernel.CE

universe u v

variable (A : Type u) [CommRing A] (E : ℕ → Type v)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

theorem squareTest_coordinates :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra A S)
      (f : ∀ i, E i →ₗ[A] S) (p : S →ₗ[A] (∀ j, E j)),
      (∀ i x, p (f i x) = Pi.single i x) ∧ ∀ i x j y, f i x * f j y = 0 := by
  let _ : Module Aᵐᵒᵖ (∀ j, E j) :=
    Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom
  have : IsCentralScalar A (∀ j, E j) := ⟨fun _ _ => rfl⟩
  refine ⟨TrivSqZeroExt A (∀ j, E j), inferInstance, inferInstance,
    fun i => (TrivSqZeroExt.inrHom A (∀ j, E j)).comp (LinearMap.single A E i),
    TrivSqZeroExt.sndHom A (∀ j, E j), fun _ _ => rfl, ?_⟩
  exact fun _ _ _ _ => TrivSqZeroExt.inr_mul_inr A _ _

end GlobalResolutions.Kernel.CE
