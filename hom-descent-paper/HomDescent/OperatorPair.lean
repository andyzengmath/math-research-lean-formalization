module

public import HomDescent.SmoothChart
public import HomDescent.LevelChart

/-!
# Balanced extension as evaluation on the operator tower

At the selected level the module identifications agree on projected vectors.
The smooth and completed charts therefore identify balanced extension with
evaluation. Transport through strict retractions gives both comparison squares
on a Hom corner.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K} {Obj : Type*}
  {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'}
  {b N j : ℕ} {U V : Obj}

namespace BalancedFamily

/-- The same coefficient projection and module vectors at the chosen level.
These equations only concern coefficients and the two module spaces. -/
structure FreePair.{ui,us,uc,ue,ux,ua,ub,ud,uk,um,uf}
    (E : BalancedFamily S T) (b N j : ℕ) (U V : Obj) where
  W : FreeTower.{ui,us,uc,ue,ux,ua,ub,ud,uk,um,um,uf}
  base : W.A.b = b
  forms : W.A.N = N
  offset : ℕ
  level : b + N + offset = j
  vectors : FreeTower.VectorTower W S U V
  smooth : FreeTower.SmoothModel vectors
  completed : FreeTower.LevelModel W T U V offset
  topology : Topology.IsInducing completed.block
  coeff : ∀ a, completed.coeff (E.coeff a) = (vectors.coeff offset).coeff a
  source : ∀ x, completed.src ((E.obj U).vector x) = (vectors.src offset).vector x
  target : ∀ y, completed.tgt ((E.obj V).vector y) = (vectors.tgt offset).vector y

variable {E : BalancedFamily S T}

namespace FreePair

variable (F : E.FreePair b N j U V)

/-- Equality on projected module vectors determines the full operator at this level. -/
theorem square (f : S.E U V) :
    F.W.tower.eval F.offset (F.smooth.chart.e f) =
      (F.completed.chart F.topology).e (E.change U V f) := by
  change F.vectors.block F.offset f = F.completed.block (E.change U V f)
  apply F.vectors.block_ext
  intro x
  rw [F.vectors.operator_block, ← F.source, F.completed.operator_block, E.eval_change, F.target]

theorem inverse_square (x : F.W.tower.limit) :
    E.change U V (F.smooth.chart.e.symm x) =
      (F.completed.chart F.topology).e.symm (F.W.tower.eval F.offset x) := by
  apply (F.completed.chart F.topology).e.injective
  rw [← F.square, F.smooth.chart.e.apply_symm_apply,
    (F.completed.chart F.topology).e.apply_symm_apply]

include F in
theorem continuous : Continuous (E.change U V) :=
  E.continuous_of_inclusion F.smooth.chart.retract (F.completed.chart F.topology).retract
    (F.W.tower.eval F.offset) (fun _ f _ ↦ F.square f)

end FreePair

/-- A pair presented as a strict summand of a free pair. Only the module
splittings are required to be compatible with scalar extension. -/
structure OperatorPair.{ui,us,uc,ue,ux,ua,ub,ud,uk,um,uf}
    (E : BalancedFamily S T) (b N j : ℕ) (U V : Obj) where
  left : Obj
  right : Obj
  ambient : FreePair.{_,_,_,ui,us,uc,ue,ux,ua,ub,ud,uk,um,uf} E b N j left right
  smooth : S.Summand U V left right
  completed : T.Summand U V left right
  src : completed.source = E.closedRetract smooth.source
  tgt : completed.target = E.closedRetract smooth.target

namespace OperatorPair

variable (P : E.OperatorPair b N j U V)

include P in
theorem continuous : Continuous (E.change U V) :=
  E.continuous_of_summand P.smooth P.completed P.src P.tgt P.ambient.continuous

def smoothRetract : CochainRetract (S.cochain U V) P.ambient.W.tower.limitC :=
  P.smooth.retract.trans P.ambient.smooth.chart.retract

def levelRetract : CochainRetract (T.cochain U V) (P.ambient.W.tower.C P.ambient.offset) :=
  P.completed.retract.trans (P.ambient.completed.chart P.ambient.topology).retract

theorem inclusion (f : S.E U V) :
    P.ambient.W.tower.eval P.ambient.offset (P.smoothRetract.incl f) =
      P.levelRetract.incl (E.change U V f) := by
  change P.ambient.W.tower.eval P.ambient.offset (P.ambient.smooth.chart.e (P.smooth.incl f)) =
    (P.ambient.completed.chart P.ambient.topology).e (P.completed.incl (E.change U V f))
  rw [P.ambient.square, E.change_incl P.smooth P.completed P.src P.tgt]

theorem retraction (x : P.ambient.W.tower.limit) :
    E.change U V (P.smoothRetract.retr x) =
      P.levelRetract.retr (P.ambient.W.tower.eval P.ambient.offset x) := by
  change E.change U V (P.smooth.retr (P.ambient.smooth.chart.e.symm x)) =
    P.completed.retr ((P.ambient.completed.chart P.ambient.topology).e.symm
      (P.ambient.W.tower.eval P.ambient.offset x))
  rw [E.change_retr P.smooth P.completed P.src P.tgt, P.ambient.inverse_square]

end OperatorPair
end BalancedFamily

/-- The identity is the splitting used for a graded-free object. -/
def Curved.Connection.identityRetract {M : Type*} [AddCommGroup M]
    [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
    (X : Curved.Connection D M) : Curved.ClosedRetract X X where
  incl := ContinuousLinearMap.id ℂ M
  retr := ContinuousLinearMap.id ℂ M
  incl_grade _ _ h := h
  retr_grade _ _ h := h
  incl_act _ _ := rfl
  retr_act _ _ := rfl
  incl_chain _ := rfl
  retr_chain _ := rfl
  split _ := rfl

def HomCoordinates.identitySummand (H : HomCoordinates Obj D) (U V : Obj) :
    H.Summand U V U V where
  source := (H.conn U).identityRetract
  target := (H.conn V).identityRetract
  incl := ContinuousLinearMap.id ℂ _
  retr := ContinuousLinearMap.id ℂ _
  eval_incl _ := rfl
  eval_retr _ := rfl

theorem Curved.ClosedRetract.eq_of_maps {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
    {X : Curved.Connection D M} {Y : Curved.Connection D N} {s t : Curved.ClosedRetract X Y}
    (incl : s.incl = t.incl) (retr : s.retr = t.retr) : s = t := by
  cases s
  cases t
  cases incl
  cases retr
  rfl

namespace BalancedFamily

theorem closedRetract_identity (E : BalancedFamily S T) (U : Obj) :
    (T.conn U).identityRetract = E.closedRetract (S.conn U).identityRetract := by
  apply Curved.ClosedRetract.eq_of_maps
  · apply E.operator_ext
    intro x
    rw [E.incl_vector]
    rfl
  · apply E.operator_ext
    intro x
    rw [E.retr_vector]
    rfl

/-- A free pair uses the identity corner at both ends. -/
def FreePair.asOperatorPair {E : BalancedFamily S T} (F : E.FreePair b N j U V) :
    E.OperatorPair b N j U V where
  left := U
  right := V
  ambient := F
  smooth := S.identitySummand U V
  completed := T.identitySummand U V
  src := E.closedRetract_identity U
  tgt := E.closedRetract_identity V

end BalancedFamily
end HomDescent
