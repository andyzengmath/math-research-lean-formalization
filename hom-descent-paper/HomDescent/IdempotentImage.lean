module

public import HomDescent.GradedModels

/-!
# The completed image of a graded equivariant idempotent

The fixed space carries the subspace norm and the restricted action.
Idempotence makes the projector a retraction onto this closed subspace.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D' : Curved.Coefficients K}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- A continuous degree-zero projector commuting with the coefficient action. -/
structure GradedIdempotent (Y : Curved.Representation D' L) where
  op : L →L[ℂ] L
  idem : ∀ x, op (op x) = op x
  grade : ∀ i x, x ∈ Y.grade i → op x ∈ Y.grade i
  equivariant : ∀ a x, op (Y.act a x) = Y.act a (op x)

namespace GradedIdempotent

variable {Y : Curved.Representation D' L} (p : GradedIdempotent Y)

/-- The fixed submodule of the projector. -/
def image : Submodule ℂ L := p.op.eqLocus (ContinuousLinearMap.id ℂ L)

@[simp] theorem mem_image (x : L) : x ∈ p.image ↔ p.op x = x := Iff.rfl

theorem image_eq_range : p.image = LinearMap.range p.op.toLinearMap := by
  apply SetLike.ext
  intro x
  constructor
  · exact fun hx ↦ ⟨x, (p.mem_image x).mp hx⟩
  · rintro ⟨y, rfl⟩
    exact p.idem y

theorem image_closed : IsClosed (p.image : Set L) :=
  p.op.isClosed_eqLocus (ContinuousLinearMap.id ℂ L)

/-- With the inherited norm the closed image is already complete. -/
def model [CompleteSpace L] : BanachModel p.image where
  Y := p.image
  complete := p.image_closed.isComplete.completeSpace_coe
  equiv := ContinuousLinearEquiv.refl ℂ p.image

theorem act_mem (a : K) (x : L) (hx : x ∈ p.image) : Y.act a x ∈ p.image := by
  rw [p.mem_image, p.equivariant, (p.mem_image x).mp hx]

/-- Restrict both the grading and the action to the fixed space. -/
def rep : Curved.Representation D' p.image where
  grade i := (Y.grade i).comap p.image.subtype
  act :=
    { toFun := fun a ↦ (Y.act a).restrict (p.act_mem a)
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

/-- Inclusion and corestriction of the given projector split the representation. -/
def split : EquivariantRetract p.rep.act Y.act where
  incl := p.image.subtypeL
  retr := p.op.codRestrict p.image p.idem
  split x := Subtype.ext x.property
  incl_act _ _ := rfl
  retr_act a x := Subtype.ext (p.equivariant a x)

theorem preserves : EquivariantRetract.PreservesGrades p.rep Y p.split where
  incl_grade _ _ hx := hx
  retr_grade i x hx := p.grade i x hx

@[simp] theorem incl_retr (x : L) : p.split.incl (p.split.retr x) = p.op x := rfl

end GradedIdempotent
end HomDescent
