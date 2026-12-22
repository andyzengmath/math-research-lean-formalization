module

public import Submersion.Formal.Homology.Reduction
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Transporting exactness along the flat quotient map

Scalar extension from R to A and then D agrees with scalar
extension from R to D. Only the map A to D needs to be flat.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

open Function TensorProduct.AlgebraTensorModule

variable {R S X Y Z : Type} [CommRing R] [CommRing S]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] {d : X →ₗ[R] Y} {f : Y →ₗ[R] Z}

theorem transitive (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Module.Flat A B]
    (h : Exact (d.lTensor A) (f.lTensor A)) : Exact (d.lTensor B) (f.lTensor B) := by
  have e : Exact (d.baseChange A) (f.baseChange A) := h
  have b : Exact ((d.baseChange A).baseChange B) ((f.baseChange A).baseChange B) :=
    Module.Flat.lTensor_exact B e
  change Exact (d.baseChange B) (f.baseChange B)
  refine Exact.of_ladder_linearEquiv_of_exact
    (e₁ := cancelBaseChange R A B B X) (e₂ := cancelBaseChange R A B B Y)
    (e₃ := cancelBaseChange R A B B Z) ?_ ?_ b
  · rw [LinearMap.baseChange_baseChange]
    ext
    simp
  · rw [LinearMap.baseChange_baseChange]
    ext
    simp

variable [Algebra R S]

abbrev fiber (I : Ideal R) (S : Type) [CommRing S] [Algebra R S] :=
  S ⧸ I.map (algebraMap R S)

def induced (I : Ideal R) (S : Type) [CommRing S] [Algebra R S] : R ⧸ I →+* fiber I S :=
  Ideal.quotientMap _ (algebraMap R S) Ideal.le_comap_map

theorem fiber_exact {I : Ideal R} (flat : (induced I S).Flat)
    (h : Exact (d.lTensor (R ⧸ I)) (f.lTensor (R ⧸ I))) :
    Exact (d.lTensor (fiber I S)) (f.lTensor (fiber I S)) := by
  let _ := (induced I S).toAlgebra
  have tower : IsScalarTower R (R ⧸ I) (fiber I S) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ft : Module.Flat (R ⧸ I) (fiber I S) := flat
  exact transitive (R ⧸ I) (fiber I S) h

end Submersion.Formal.Homology
