module

public import HomDescent.FiniteTensor
public import HomDescent.ScaleModule

/-!
# A finite free connection in smooth tensor coordinates

Transport the given connection through the finite tensor equivalence and
the chosen assembly of the generators. The grading is the inverse image of
the given grading, and the coordinate formula identifies it with the closed
span of the homogeneous pure tensors.
-/

@[expose] public section

noncomputable section
namespace HomDescent

namespace Curved.Connection

variable {A : Type} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Coefficients A} {M P : Type}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  [IsTopologicalAddGroup P] [ContinuousConstSMul ℂ P]
  (X : Connection D M) (e : P ≃L[ℂ] M)

/-- Pull back both the action and the differential through the same equivalence. -/
def pullback : Connection D P where
  grade r := (X.grade r).comap e.toLinearEquiv.toLinearMap
  act := e.conjContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom.comp X.act
  act_grade := by
    intro i j a x ha hx
    change e (e.symm (X.act a (e x))) ∈ X.grade (i + j)
    rw [e.apply_symm_apply]
    exact X.act_grade ha hx
  d := e.conjContinuousAlgEquiv.symm X.d
  d_grade := by
    intro i x hx
    change e (e.symm (X.d (e x))) ∈ X.grade (i + 1)
    rw [e.apply_symm_apply]
    exact X.d_grade i (e x) hx
  leibniz := by
    intro a x
    change e.symm (X.d (e (e.symm (X.act a (e x))))) =
      e.symm (X.act (D.d a) (e x)) + e.symm (X.act (D.parity a) (e (e.symm (X.d (e x)))))
    rw [e.apply_symm_apply, e.apply_symm_apply, X.leibniz, map_add]

theorem pullback_curved (h : X.IsCurved) : (X.pullback e).IsCurved := by
  intro x
  change e.symm (X.d (e (e.symm (X.d (e x))))) = e.symm (X.act D.c (e x))
  rw [e.apply_symm_apply, h (e x)]

theorem pullback_act (a : A) (x : P) : e ((X.pullback e).act a x) = X.act a (e x) :=
  e.apply_symm_apply (X.act a (e x))

theorem pullback_chain (x : P) : e ((X.pullback e).d x) = X.d (e x) :=
  e.apply_symm_apply (X.d (e x))

def pullbackIso : GradedIso (X.pullback e).toRepresentation X.toRepresentation where
  e := e
  grade _ _ := Iff.rfl
  act := X.pullback_act e

end Curved.Connection

namespace FormScale

variable {A : Type} [Ring A] [Algebra ℂ A] [UniformSpace A] [T2Space A]
  [IsUniformAddGroup A] [CompleteSpace A] [PolynormableSpace ℂ A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N) (ht : F.Defining)
  {M : Type} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M] {ι : Type} [Fintype ι]

/-- Assemble a smooth tensor as a vector of the given finite free module. -/
def finiteModuleEquiv {Y : Curved.Representation D M} (b0 : Curved.FiniteFree Y ι) :
    F.Smooth (ι → ℂ) ≃L[ℂ] M :=
  (F.finiteTensorEquiv ht ι).trans b0.assemble

theorem finiteModuleEquiv_pure {Y : Curved.Representation D M} (b0 : Curved.FiniteFree Y ι)
    (a : A) (v : ι → ℂ) :
    F.finiteModuleEquiv ht b0 (F.pureTensor (ι → ℂ) a v) = b0.assemble (fun i ↦ v i • a) :=
  congrArg b0.assemble (F.finiteTensorEquiv_pure ht ι a v)

variable (X : Curved.Connection D M) (b0 : Curved.FiniteFree X.toRepresentation ι)
  (curved : X.IsCurved)

/-- The actual finite free connection on the smooth tensor over its graded fiber. -/
def finiteFree : F.Free (ι → ℂ) (Fibers.byDegree (fun _ : ι ↦ ℂ) b0.degree) where
  X := X.pullback (F.finiteModuleEquiv ht b0)
  curved := X.pullback_curved (F.finiteModuleEquiv ht b0) curved
  regular := by
    intro a c v
    apply (F.finiteModuleEquiv ht b0).injective
    rw [X.pullback_act, F.finiteModuleEquiv_pure, F.finiteModuleEquiv_pure, ← b0.act]
    apply congrArg b0.assemble
    funext i
    exact Algebra.mul_smul_comm (v i) a c
  grades := by
    intro r
    apply Submodule.ext
    intro x
    change b0.assemble (F.finiteTensorEquiv ht ι x) ∈ X.grade r ↔ _
    rw [b0.grade]
    exact F.finiteTensorEquiv_grade ht ι b0.degree r x

/-- The assembly isomorphism respects grades and the coefficient action. -/
def finiteIso : Curved.GradedIso (F.finiteFree ht X b0 curved).X.toRepresentation
    X.toRepresentation :=
  X.pullbackIso (F.finiteModuleEquiv ht b0)

theorem finiteIso_chain (x : F.Smooth (ι → ℂ)) :
    (F.finiteIso ht X b0 curved).e ((F.finiteFree ht X b0 curved).X.d x) =
      X.d ((F.finiteIso ht X b0 curved).e x) :=
  X.pullback_chain (F.finiteModuleEquiv ht b0) x

end FormScale
end HomDescent
