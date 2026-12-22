module

public import HomDescent.Double

/-!
# The graded complement of a split module

The kernel of the retraction carries the restricted grading and action.
The continuous splitting identifies the sum with the original ambient
representation before any connection is chosen on the complement.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Curved

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] {D : Coefficients A}
  {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]

/-- A continuous graded direct summand of the underlying module. -/
structure GradedSplit (X : Representation D M) (Y : Representation D N) where
  incl : M →L[ℂ] N
  retr : N →L[ℂ] M
  incl_grade : ∀ i x, x ∈ X.grade i → incl x ∈ Y.grade i
  retr_grade : ∀ i y, y ∈ Y.grade i → retr y ∈ X.grade i
  incl_act : ∀ a x, incl (X.act a x) = Y.act a (incl x)
  retr_act : ∀ a y, retr (Y.act a y) = X.act a (retr y)
  split : ∀ x, retr (incl x) = x

namespace GradedSplit

variable {X : Representation D M} {Y : Representation D N} (s : GradedSplit X Y)

theorem act_mem (a : A) (y : N) (hy : y ∈ s.retr.ker) : Y.act a y ∈ s.retr.ker := by
  change s.retr y = 0 at hy
  change s.retr (Y.act a y) = 0
  rw [s.retr_act, hy, map_zero]

/-- The complementary summand with the induced topology. -/
def complement : Representation D s.retr.ker where
  grade i := (Y.grade i).comap s.retr.ker.subtype
  act :=
    { toFun := fun a ↦ (Y.act a).restrict (s.act_mem a)
      map_zero' := ContinuousLinearMap.ext fun x ↦
        Subtype.ext (DFunLike.congr_fun (map_zero Y.act) x.val)
      map_one' := ContinuousLinearMap.ext fun x ↦
        Subtype.ext (DFunLike.congr_fun (map_one Y.act) x.val)
      map_add' a b := ContinuousLinearMap.ext fun x ↦
        Subtype.ext (DFunLike.congr_fun (map_add Y.act a b) x.val)
      map_mul' a b := ContinuousLinearMap.ext fun x ↦
        Subtype.ext (DFunLike.congr_fun (map_mul Y.act a b) x.val)
      commutes' c := ContinuousLinearMap.ext fun x ↦
        Subtype.ext (DFunLike.congr_fun (Y.act.commutes c) x.val) }
  act_grade := by
    intro i j a x ha hx
    exact Y.act_grade (j := j) (x := x.val) ha hx

/-- The inverse sends y to the pair consisting of its retraction and its remainder. -/
def iso : GradedIso (X.prod s.complement) Y where
  e := (ContinuousLinearEquiv.equivOfRightInverse s.retr s.incl s.split).symm
  grade := by
    intro i z
    change (z.1 ∈ X.grade i ∧ z.2.val ∈ Y.grade i) ↔ s.incl z.1 + z.2.val ∈ Y.grade i
    constructor
    · exact fun h ↦ (Y.grade i).add_mem (s.incl_grade i _ h.1) h.2
    · intro h
      have hz : s.retr z.2.val = 0 := z.2.property
      have hx := s.retr_grade i _ h
      rw [map_add, s.split, hz, add_zero] at hx
      exact ⟨hx, ((Y.grade i).add_mem_iff_right (s.incl_grade i _ hx)).mp h⟩
  act a z := by
    change s.incl (X.act a z.1) + Y.act a z.2.val = Y.act a (s.incl z.1 + z.2.val)
    rw [s.incl_act, map_add]

end GradedSplit
end HomDescent.Curved
