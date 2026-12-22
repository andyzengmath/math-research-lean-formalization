module

public import HomDescent.IdempotentImage

/-!
# Scalar extension of a graded summand

Extend the composite of the smooth inclusion and retraction as a degree-zero
map. Its completed image carries the balanced tensor of the summand, with
the connection induced from the summand's own smooth differential.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe w

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A}
  {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
  {X : Curved.Connection D M} {Z : Curved.Connection D N}

/-- The graded projection of the ambient module onto the given summand. -/
def EquivariantRetract.projector (s : EquivariantRetract Z.act X.act)
    (hs : EquivariantRetract.Graded Z X s) : X.hom X 0 := by
  refine ⟨s.incl.comp s.retr, ⟨?_, ?_⟩⟩
  · intro i x hx
    rw [add_zero]
    exact hs.incl_grade i _ (hs.retr_grade i x hx)
  · intro i a _ x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      s.retr_act, s.incl_act, zero_mul, zpow_zero, one_smul]

namespace BalancedConnectionData

variable {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D' : Curved.Coefficients K} {p : CoefficientProjection D D'}
  {L : Type w} [NormedAddCommGroup L] [NormedSpace ℂ L]
  {Y : Curved.Representation D' L} (E : BalancedConnectionData p X Y)
  (s : EquivariantRetract Z.act X.act) (hs : EquivariantRetract.Graded Z X s)

/-- Extend the smooth projector in the balanced Hom space. -/
def completedProjector : E.connection.hom E.connection 0 :=
  E.gradedExtension.extend E.gradedExtension p.grade (s.projector hs)

theorem completedProjector_vector (x : M) :
    (E.completedProjector s hs).val (E.vector x) = E.vector (s.incl (s.retr x)) :=
  E.gradedExtension.extend_vector E.gradedExtension p.grade (s.projector hs) x

theorem completedProjector_tmul (α : K) (x : M) :
    (E.completedProjector s hs).val (Y.act α (E.vector x)) =
      Y.act α (E.vector (s.incl (s.retr x))) := by
  have h := E.gradedExtension.extend_tmul E.gradedExtension p.grade (s.projector hs) α x
  rw [Curved.Coefficients.twist, ite_eq_left Even.zero, ContinuousLinearMap.id_apply] at h
  exact h

theorem completedProjector_idem (z : L) :
    (E.completedProjector s hs).val ((E.completedProjector s hs).val z) =
      (E.completedProjector s hs).val z := by
  have h : (E.completedProjector s hs).val.comp (E.completedProjector s hs).val =
      (E.completedProjector s hs).val := by
    apply E.vector_ext
    intro x
    rw [ContinuousLinearMap.comp_apply, E.completedProjector_vector,
      E.completedProjector_vector, s.split]
  exact DFunLike.congr_fun h z

theorem completedProjector_equivariant (α : K) (z : L) :
    (E.completedProjector s hs).val (Y.act α z) = Y.act α ((E.completedProjector s hs).val z) := by
  have h : (E.completedProjector s hs).val.comp (Y.act α) =
      (Y.act α).comp (E.completedProjector s hs).val := by
    apply E.vector_ext
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      E.completedProjector_tmul, E.completedProjector_vector]
  exact DFunLike.congr_fun h z

def idempotent : GradedIdempotent Y where
  op := (E.completedProjector s hs).val
  idem := E.completedProjector_idem s hs
  grade i x hx := by
    have h := (E.completedProjector s hs).property.1 i x hx
    rw [add_zero] at h
    exact h
  equivariant := E.completedProjector_equivariant s hs

theorem idempotent_vector (x : M) :
    (E.idempotent s hs).op (E.vector x) = E.vector (s.incl (s.retr x)) :=
  E.completedProjector_vector s hs x

theorem idempotent_commute (x : M) :
    E.vector (s.incl (s.retr x)) =
      (E.idempotent s hs).split.incl ((E.idempotent s hs).split.retr (E.vector x)) := by
  rw [(E.idempotent s hs).incl_retr, E.idempotent_vector]

variable [CompleteSpace L]

/-- The image of the extended idempotent realizes the completed balanced summand. -/
def onImage : BalancedConnectionData p Z (E.idempotent s hs).rep :=
  E.summand (Y := Z) (Y' := (E.idempotent s hs).rep) s (E.idempotent s hs).split
    (E.idempotent s hs).model (E.idempotent_commute s hs) hs (E.idempotent s hs).preserves

@[simp] theorem onImage_vector (y : N) :
    (E.onImage s hs).vector y = (E.idempotent s hs).split.retr (E.vector (s.incl y)) := rfl

theorem onImage_incl (y : N) :
    (E.idempotent s hs).split.incl ((E.onImage s hs).vector y) = E.vector (s.incl y) := by
  rw [E.onImage_vector, ← E.idempotent_commute, s.split]

theorem onImage_retr (x : M) :
    (E.onImage s hs).vector (s.retr x) = (E.idempotent s hs).split.retr (E.vector x) := by
  rw [E.onImage_vector, E.idempotent_commute, (E.idempotent s hs).split.split]

end BalancedConnectionData
end HomDescent
