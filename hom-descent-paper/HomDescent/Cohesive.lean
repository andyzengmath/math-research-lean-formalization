module

public import HomDescent.ScaleSummand
public import HomDescent.FiniteTransport
public import HomDescent.GradedSplit

/-!
# Cohesive modules as strict summands of smooth free tensors

Project a connection onto the chosen graded complement and form the curved
double. The enlargement has a closed retraction onto the original module.
Transport this retraction through the assembly of the finite free tensor.
-/

@[expose] public section

noncomputable section
namespace HomDescent

namespace Curved.ClosedRetract

variable {A : Type} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Coefficients A} {M P Q : Type}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  [IsTopologicalAddGroup P] [ContinuousConstSMul ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [ContinuousConstSMul ℂ Q]
  {X : Connection D M} {Z : Connection D Q}

/-- Change the ambient module of a closed splitting along a graded isomorphism
intertwining the differentials. -/
def transport (s : ClosedRetract X Z) (Y : Connection D P)
    (e : GradedIso Y.toRepresentation Z.toRepresentation)
    (chain : ∀ y, e.e (Y.d y) = Z.d (e.e y)) : ClosedRetract X Y where
  incl := e.e.symm.toContinuousLinearMap.comp s.incl
  retr := s.retr.comp e.e.toContinuousLinearMap
  incl_grade i x hx := (e.symm_grade i _).mpr (s.incl_grade i x hx)
  retr_grade i y hy := s.retr_grade i _ ((e.grade i y).mp hy)
  incl_act a x := by
    change e.e.symm (s.incl (X.act a x)) = Y.act a (e.e.symm (s.incl x))
    rw [s.incl_act, e.symm_act]
  retr_act a y := by
    change s.retr (e.e (Y.act a y)) = X.act a (s.retr (e.e y))
    rw [e.act, s.retr_act]
  incl_chain x := by
    change Y.d (e.e.symm (s.incl x)) = e.e.symm (s.incl (X.d x))
    apply e.e.injective
    rw [chain, e.e.apply_symm_apply, e.e.apply_symm_apply, s.incl_chain]
  retr_chain y := by
    change X.d (s.retr (e.e y)) = s.retr (e.e (Y.d y))
    rw [chain, s.retr_chain]
  split x := by
    change s.retr (e.e (e.e.symm (s.incl x))) = x
    rw [e.e.apply_symm_apply, s.split]

end Curved.ClosedRetract

namespace FormScale

variable {A : Type} [Ring A] [Algebra ℂ A] [UniformSpace A] [T2Space A]
  [IsUniformAddGroup A] [CompleteSpace A] [PolynormableSpace ℂ A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N) (ht : F.Defining)
  {M P Q : Type}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  [IsTopologicalAddGroup P] [ContinuousConstSMul ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [ContinuousConstSMul ℂ Q]
  (X : Curved.Connection D M) (hX : X.IsCurved) {ι : Type} [Finite ι]

/-- Represent the ambient finite free module by one complex line per generator. -/
def finiteSummand (Z : Curved.Connection D Q) (hZ : Z.IsCurved)
    (b0 : Curved.FiniteFree Z.toRepresentation ι) (r : Curved.ClosedRetract X Z) :
    F.Summand := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : F.FreeObject := {
    I := ι
    B := fun _ ↦ ℂ
    degree := b0.degree
    data := F.finiteFree ht Z b0 hZ }
  exact {
    Space := M
    conn := X
    curved := hX
    ambient := U
    split := r.transport U.data.X (F.finiteIso ht Z b0 hZ) (F.finiteIso_chain ht Z b0 hZ) }

variable (L : Curved.Representation D P) {Z : Curved.Representation D Q}
  (b0 : Curved.FiniteFree Z ι) (s : Curved.GradedIso (X.toRepresentation.prod L) Z)

/-- Section 6 supplies a strict splitting from the original graded presentation. -/
def cohesive : F.Summand := by
  let Y := X.projectComplement L b0.connection s
  let c : Curved.FiniteFree (X.enlarge Y).toRepresentation (ι ⊕ ι) :=
    (b0.prod b0.shift).pullback (X.enlargeIso Y s)
  exact F.finiteSummand ht X hX (X.enlarge Y) (X.enlarge_curved Y hX) c (X.closedRetract Y)

theorem cohesive_space : (F.cohesive ht X hX L b0 s).Space = M := rfl

theorem cohesive_conn : (F.cohesive ht X hX L b0 s).conn = X := rfl

theorem cohesive_degree :
    (F.cohesive ht X hX L b0 s).ambient.degree =
      Sum.elim b0.degree (fun i ↦ b0.degree i + 1) := rfl

/-- A graded inclusion and retraction suffice. Their kernel supplies the complement. -/
def cohesiveOfSplit (r : Curved.GradedSplit X.toRepresentation Z) : F.Summand :=
  F.cohesive ht X hX r.complement b0 r.iso

theorem cohesiveOfSplit_conn (r : Curved.GradedSplit X.toRepresentation Z) :
    (F.cohesiveOfSplit ht X hX b0 r).conn = X := rfl

end FormScale
end HomDescent
