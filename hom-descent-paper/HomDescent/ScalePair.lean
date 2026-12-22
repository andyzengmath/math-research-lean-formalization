module

public import HomDescent.RegroupGrade
public import HomDescent.RegroupTransition
public import HomDescent.ScaleModule
public import HomDescent.ScaleParametrix

/-!
# A pair of smooth free modules over one coefficient scale

The two smooth connections determine the completed Hom differential.
Regrouping supplies the generator coordinates before the differential
is packaged as a tower, avoiding a dependence on the Hom comparison.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ}

/-- The two modules and the coefficient hypotheses common to them. -/
structure Pair (F : FormScale D b N) (P : Fibers.{u,u,u,u}) where
  defining : F.Defining
  bounds : F.AlgebraBounds
  src : F.Free (∀ s, P.B s) P.inputGrade
  tgt : F.Free (∀ t, P.C t) P.outputGrade

namespace Pair

variable {F : FormScale D b N} {P : Fibers.{u,u,u,u}} [DecidableEq P.I] [DecidableEq P.J]
  [IsTopologicalAddGroup A] (M : F.Pair P)

/-- The inverse to generator restriction is signed linear extension. -/
def blocks : (F.shifted P).blocks.BlockCoordinates :=
  M.src.blockCoordinates M.tgt M.defining M.bounds (R := (F.shifted P).blocks)
    (F.regroup P)
    (fun n k x ↦ (M.src.maps_iff M.tgt M.defining M.bounds n k _).trans
      (F.regroup_grade P n k x).symm)
    (F.regroup_down P)

def levels : (F.shifted P).blocks.ModuleLevels := M.blocks.moduleLevels

abbrev tower := M.levels.differential.tower

/-- The total coefficient and fiber coordinates for the analytic construction. -/
def coordinates : M.tower.Coordinates.{u,u,u,u} where
  A := F.V
  B := ∀ s, P.B s
  C := ∀ t, P.C t
  tensor := F.totalTensor P
  op := F.regroup P
  p n := F.down (Nat.le_succ n)
  transition n x := ContinuousLinearMap.ext fun v ↦ F.regroup_down P (Nat.le_succ n) x v
  formDegree := F.grade
  inputDegree := P.inputGrade
  outputDegree := P.outputGrade
  grade := F.regroup_grade P

def chart : F.Chart M.coordinates where
  equiv n := ContinuousLinearEquiv.refl ℂ (F.V n)
  form _ _ _ := Iff.rfl
  transition n := F.down_read (Nat.le_succ n)

def regularizer (R : F.Parametrix) : M.coordinates.Regularizer :=
  R.onTower M.chart M.bounds

theorem regularizer_bound (R : F.Parametrix) : (M.regularizer R).N = N := rfl

theorem regularizer_d (R : F.Parametrix) (n : ℕ) (x : F.V n) :
    (M.regularizer R).d n x = M.bounds.derivative n x := rfl

theorem drop_eq (n k : ℕ) : M.coordinates.drop n k = F.down (Nat.le_add_right n k) := by
  apply F.ext_read
  intro x
  exact (M.chart.drop_read n k x).trans (F.down_read _ x).symm

theorem link_eq {m n : ℕ} (h : m = n + 1) :
    M.coordinates.link h = F.down (show n ≤ m by omega) := by
  subst m
  rfl

end Pair
end HomDescent.FormScale
