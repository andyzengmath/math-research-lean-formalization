module

public import GlobalResolutions.BalancedBaseGrade
public import GlobalResolutions.BalancedDifferential
public import HolFol.Cylinder

/-!
# Commutative dg algebras as graded algebras with a differential

The commutative dg algebras of the package `HolFol` are the structures `HolFol.Cdga`, for example
the Chevalley–Eilenberg algebra `B` of a Lie algebroid or an `L∞`-algebroid over a manifold `M`. A
homomorphism from `A` to the part of degree zero of `B` is a structure `HolFol.Cdga.Functions`, for
example the inclusion of the smooth functions on `M`.

In this file we translate these structures to the graded algebras, the differentials and the
homomorphisms of graded algebras for which right modules and their connections are defined:

* `HolFol.Cdga.ringGrade` and `HolFol.Cdga.differential`: the grading and the differential of a
  commutative dg algebra;
* `HolFol.Cdga.Functions.scalarMap`: the functions as a homomorphism of graded algebras, where `A`
  is concentrated in degree zero;
* `HolFol.CdgaHom.scalarMap`: a homomorphism of commutative dg algebras.

The signs `(-1) ^ n` are written as `n.negOnePow` in the package `HolFol` and as `koszul n` here.
The two notations are compared in `negOnePow_eq_koszul` and `negOnePow_smul_eq_koszul_smul`.
-/

@[expose] public section

noncomputable section

open GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions

/-- The two notations for the sign `(-1) ^ n` agree. -/
theorem negOnePow_eq_koszul (n : ℤ) : (n.negOnePow : ℤ) = koszul n := by
  rw [koszul]
  split
  · rw [Int.negOnePow_even n (Int.even_iff.2 ‹_›), Units.val_one]
  · rw [Int.negOnePow_odd n (Int.odd_iff.2 (by omega)), Units.val_neg, Units.val_one]

/-- The two notations for the action of the sign `(-1) ^ n` on an additive group agree. -/
theorem negOnePow_smul_eq_koszul_smul {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    n.negOnePow • x = koszul n • x := by
  rw [Units.smul_def, negOnePow_eq_koszul]

end GlobalResolutions

open GlobalResolutions

namespace HolFol

variable {A B B' B'' : Type*} [CommRing A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
  [Ring B'] [Algebra ℝ B'] [Ring B''] [Algebra ℝ B'']

namespace Cdga

/-- The grading of a commutative dg algebra. -/
def ringGrade (𝓑 : Cdga ℝ B) : RingGrade B where
  grade := ⟨𝓑.gr, inferInstance⟩
  one_mem := SetLike.GradedOne.one_mem (A := 𝓑.gr)
  mul_mem {i j a b} (ha : a ∈ 𝓑.gr i) (hb : b ∈ 𝓑.gr j) := SetLike.GradedMul.mul_mem ha hb

/-- A commutative dg algebra is commutative in the graded sense. -/
theorem gradedComm (𝓑 : Cdga ℝ B) : 𝓑.ringGrade.GradedComm :=
  fun {i j a b} (ha : a ∈ 𝓑.gr i) (hb : b ∈ 𝓑.gr j) => by
    rw [𝓑.comm ha hb, negOnePow_smul_eq_koszul_smul]

/-- The differential of a commutative dg algebra. -/
def differential (𝓑 : Cdga ℝ B) : Differential 𝓑.ringGrade where
  toLinearMap := 𝓑.d
  degree {i b} (hb : b ∈ 𝓑.gr i) := 𝓑.d_mem hb
  square := 𝓑.d_d
  leibniz {i b} (hb : b ∈ 𝓑.gr i) b' := by rw [𝓑.d_mul hb, negOnePow_smul_eq_koszul_smul]

end Cdga

variable {𝓑 : Cdga ℝ B} {𝓑' : Cdga ℝ B'} {𝓑'' : Cdga ℝ B''}

namespace Cdga.Functions

/-- The functions as a homomorphism of graded algebras from `A`, in degree zero, to `𝓑`. -/
def scalarMap (f : 𝓑.Functions A) : ScalarMap (RingGrade.base A) 𝓑.ringGrade :=
  ScalarMap.fromBase f.toAlgHom f.map_mem

/-- The functions commute with all elements of `𝓑`. -/
theorem mul_comm (f : 𝓑.Functions A) (a : A) (b : B) : f.toAlgHom a * b = b * f.toAlgHom a :=
  f.scalarMap.central (RingGrade.base_zero A) 𝓑.gradedComm a b

end Cdga.Functions

namespace CdgaHom

variable {f : 𝓑.Functions A} {f' : 𝓑'.Functions A} {f'' : 𝓑''.Functions A}

/-- A homomorphism of commutative dg algebras as a homomorphism of graded algebras. -/
def scalarMap (φ : CdgaHom 𝓑 𝓑') : ScalarMap 𝓑.ringGrade 𝓑'.ringGrade where
  hom := φ.toAlgHom
  preserves {i b} (hb : b ∈ 𝓑.gr i) := φ.map_mem hb

theorem scalarMap_commutes (φ : CdgaHom 𝓑 𝓑') :
    φ.scalarMap.Commutes 𝓑.differential 𝓑'.differential := φ.map_d

/-- The identity is the identity on functions. -/
theorem isOver_id (f : 𝓑.Functions A) : (CdgaHom.id 𝓑).IsOver f f := fun _ => rfl

/-- The composition of homomorphisms which are the identity on functions is the identity on
functions. -/
theorem IsOver.comp {ψ : CdgaHom 𝓑' 𝓑''} {φ : CdgaHom 𝓑 𝓑'} (hψ : ψ.IsOver f' f'')
    (hφ : φ.IsOver f f') : (ψ.comp φ).IsOver f f'' := fun a =>
  (congrArg ψ.toAlgHom (hφ a)).trans (hψ a)

/-- The condition `φ.IsOver f f'` for the homomorphisms of graded algebras. -/
theorem IsOver.scalarMap {φ : CdgaHom 𝓑 𝓑'} (hφ : φ.IsOver f f') (a : A) :
    φ.scalarMap.hom (f.scalarMap.hom a) = f'.scalarMap.hom a := hφ a

end CdgaHom

end HolFol
