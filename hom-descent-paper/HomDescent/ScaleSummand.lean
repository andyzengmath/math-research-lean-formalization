module

public import HomDescent.FreeDescent
public import HomDescent.SplitExtension
public import HomDescent.SplitImage
public import HomDescent.OperatorPair

/-!
# Strict summands of the smooth free modules

The smooth inclusion and retraction select a closed image on each
completed free module. Its balanced universal property and induced
connection give the canonical scalar extension of the summand.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ}

/-- A smooth module with a chosen closed splitting in a free module. -/
structure Summand (F : FormScale D b N) where
  Space : Type u
  [add : AddCommGroup Space]
  [scalar : Module ℂ Space]
  [topology : TopologicalSpace Space]
  [topAdd : IsTopologicalAddGroup Space]
  [topScalar : ContinuousConstSMul ℂ Space]
  conn : Curved.Connection D Space
  curved : conn.IsCurved
  ambient : F.FreeObject
  split : Curved.ClosedRetract conn ambient.data.X

attribute [instance] Summand.add Summand.scalar Summand.topology
  Summand.topAdd Summand.topScalar

/-- A balanced extension of a smooth splitting, with its strict completed maps.
The two vector identities are the naturality conditions on the module maps. -/
structure ExtendedSplit {K M Y L : Type u} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
    {D' : Curved.Coefficients K} (p : CoefficientProjection D D')
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousConstSMul ℂ Y]
    [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L]
    {X : Curved.Connection D M} {Z : Curved.Connection D Y}
    (s : Curved.ClosedRetract Z X) (T : Curved.Connection D' L) (v : M →L[ℂ] L) where
  Space : Type u
  [add : AddCommGroup Space]
  [scalar : Module ℂ Space]
  [topology : TopologicalSpace Space]
  [topAdd : IsTopologicalAddGroup Space]
  [topScalar : ContinuousConstSMul ℂ Space]
  conn : Curved.Connection D' Space
  curved : conn.IsCurved
  split : Curved.ClosedRetract conn T
  extension : GradedExtension.{u} p.coeff Z conn
  chain : ∀ y, conn.d (extension.vector y) = extension.vector (Z.d y)
  incl : ∀ y, split.incl (extension.vector y) = v (s.incl y)
  retr : ∀ x, split.retr (v x) = extension.vector (s.retr x)

attribute [instance] ExtendedSplit.add ExtendedSplit.scalar ExtendedSplit.topology
  ExtendedSplit.topAdd ExtendedSplit.topScalar

/-- Take the closed image of the extended degree-zero projector. -/
def extendSplit {K M Y L : Type u} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
    {D' : Curved.Coefficients K} {p : CoefficientProjection D D'}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousConstSMul ℂ Y]
    [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
    {X : Curved.Connection D M} {Z : Curved.Connection D Y}
    {W : Curved.Representation D' L}
    (E : BalancedConnectionData p X W) (s : Curved.ClosedRetract Z X) (h : Z.IsCurved) :
    ExtendedSplit p s E.connection E.vector where
  Space := (E.idempotent s.equivariant s.graded).image
  conn := E.imageConn s
  curved := E.image_curved s h
  split := E.imageRetract s
  extension := (E.imageData s).gradedExtension
  chain := (E.imageData s).vector_chain
  incl := E.image_incl s
  retr := E.image_retr s

variable {F : FormScale D b N}

/-- A free module is its own strict enlargement. -/
def FreeObject.asSummand (U : F.FreeObject) : F.Summand where
  Space := U.smoothSpace
  conn := U.data.X
  curved := U.data.curved
  ambient := U
  split := U.data.X.identityRetract

namespace Estimates

variable [IsTopologicalAddGroup A] (H : F.Estimates)

def smoothSplits : SplitFamily H.smooth F.Summand where
  ambient U := U.ambient
  Space U := U.Space
  conn U := U.conn
  curved U := U.curved
  split U := U.split

/-- The completed image and its two natural splitting maps. -/
def imageAt (n : ℕ) (U : F.Summand) :
    ExtendedSplit (H.bounds.level n).projection U.split ((H.completed n).conn U.ambient)
      ((H.extension n).obj U.ambient).vector :=
  extendSplit (U.ambient.data.balanced H.defining H.bounds n) U.split U.curved

def levelSplits (n : ℕ) : SplitFamily (H.completed n) F.Summand where
  ambient U := U.ambient
  Space U := (H.imageAt n U).Space
  add U := (H.imageAt n U).add
  scalar U := (H.imageAt n U).scalar
  topology U := (H.imageAt n U).topology
  topAdd U := (H.imageAt n U).topAdd
  topScalar U := (H.imageAt n U).topScalar
  conn U := (H.imageAt n U).conn
  curved U := (H.imageAt n U).curved
  split U := (H.imageAt n U).split

/-- The balanced extension of every summand uses the same coefficient projection. -/
def cornerExtension (n : ℕ) :
    BalancedFamily H.smoothSplits.coordinates (H.levelSplits n).coordinates where
  toCoefficientProjection := (H.bounds.level n).projection
  obj U := (H.imageAt n U).extension
  vector_chain U := (H.imageAt n U).chain

theorem matched (n : ℕ) :
    MatchedSplits H.smoothSplits (H.levelSplits n) (H.extension n) (H.cornerExtension n) where
  ambient _ := rfl
  incl U := (H.imageAt n U).incl
  retr U := (H.imageAt n U).retr

end Estimates
end HomDescent.FormScale
