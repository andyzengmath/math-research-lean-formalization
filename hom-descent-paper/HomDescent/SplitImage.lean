module

public import HomDescent.ScalarSummand
public import HomDescent.BalancedProjection

/-!
# Scalar extension of a strict module splitting

The completed image of the smooth projector carries the connection
induced from the summand. The two splitting maps intertwine the induced
connections because they do so on the dense images of smooth vectors.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K}
  {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
  {X : Curved.Connection D M} {Z : Curved.Connection D N}

namespace Curved.ClosedRetract

variable (s : ClosedRetract Z X)

/-- The splitting of the underlying modules. -/
def equivariant : EquivariantRetract Z.act X.act where
  incl := s.incl
  retr := s.retr
  split := s.split
  incl_act := s.incl_act
  retr_act := s.retr_act

theorem graded : EquivariantRetract.Graded Z X s.equivariant where
  incl_grade := s.incl_grade
  retr_grade := s.retr_grade

end Curved.ClosedRetract

namespace BalancedConnectionData

variable {p : CoefficientProjection D D'}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
  {Y : Curved.Representation D' L} (E : BalancedConnectionData p X Y)

/-- A continuous map agreeing on projected vectors with a smooth chain map
commutes with the induced connections. -/
theorem chain_of_vector {J : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
    {V : Curved.Representation D' J} (F : BalancedConnectionData p Z V)
    (f : M →L[ℂ] N) (g : L →L[ℂ] J)
    (vector : ∀ x, g (E.vector x) = F.vector (f x))
    (hf : ∀ x, Z.d (f x) = f (X.d x)) (z : L) :
    F.connection.d (g z) = g (E.connection.d z) := by
  have dense := E.toBalancedExtension.dense p.dense
  refine dense.induction_on z (isClosed_eq (F.connection.d.continuous.comp g.continuous)
    (g.continuous.comp E.connection.d.continuous)) ?_
  intro x
  rw [vector, F.vector_chain, E.vector_chain, vector, hf]

variable [CompleteSpace L] (s : Curved.ClosedRetract Z X)

/-- The completed summand as the closed image of the extended projector. -/
def imageData : BalancedConnectionData p Z (E.idempotent s.equivariant s.graded).rep :=
  E.onImage s.equivariant s.graded

def imageConn : Curved.Connection D' (E.idempotent s.equivariant s.graded).image :=
  (E.imageData s).connection

theorem image_curved (hZ : Z.IsCurved) : (E.imageConn s).IsCurved :=
  (E.imageData s).connection_curved hZ

/-- The canonical splitting of the closed image is strict for the two connections. -/
def imageRetract : Curved.ClosedRetract (E.imageConn s) E.connection := by
  let I := E.idempotent s.equivariant s.graded
  exact {
    incl := I.split.incl
    retr := I.split.retr
    incl_grade := I.preserves.incl_grade
    retr_grade := I.preserves.retr_grade
    incl_act := I.split.incl_act
    retr_act := I.split.retr_act
    incl_chain := (E.imageData s).chain_of_vector E s.incl I.split.incl
      (E.onImage_incl s.equivariant s.graded) s.incl_chain
    retr_chain := E.chain_of_vector (E.imageData s) s.retr I.split.retr
      (fun x ↦ (E.onImage_retr s.equivariant s.graded x).symm) s.retr_chain
    split := I.split.split }

theorem image_incl (z : N) :
    (E.imageRetract s).incl ((E.imageData s).vector z) = E.vector (s.incl z) :=
  E.onImage_incl s.equivariant s.graded z

theorem image_retr (x : M) :
    (E.imageRetract s).retr (E.vector x) = (E.imageData s).vector (s.retr x) :=
  (E.onImage_retr s.equivariant s.graded x).symm

end BalancedConnectionData

/-- Assemble the objectwise extensions at one coefficient projection.
For closed images, take `imageData` and its induced connection `imageConn`. -/
def BalancedFamily.ofConnectionData {Obj : Type*} (S : HomCoordinates Obj D)
    (T : HomCoordinates Obj D') (p : CoefficientProjection D D')
    (data : ∀ U, BalancedConnectionData p (S.conn U) (T.conn U).toRepresentation)
    (same : ∀ U, T.conn U = (data U).connection) : BalancedFamily S T where
  toCoefficientProjection := p
  obj U :=
    { toBalancedExtension := (data U).toBalancedExtension
      grade := (data U).grade }
  vector_chain U x := by
    have hd : (T.conn U).d = (data U).connection.d :=
      congrArg (fun Z : Curved.Connection D' (T.Space U) ↦ Z.d) (same U)
    change (T.conn U).d ((data U).vector x) = (data U).vector ((S.conn U).d x)
    rw [hd, (data U).vector_chain]

end HomDescent
