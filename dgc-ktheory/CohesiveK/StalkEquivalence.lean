module

public import CohesiveK.Cohomology

/-!
# Integral stalk comparison on bounded coefficients

Generation uses the lowest degree. For independence use the Euler invariant
in the larger exact group of arbitrary systems of one-form operators.
This argument works in positive characteristic too.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {J : Type w}
  (A : Positive k ι J)

theorem detect_inclusion :
    (detect A).comp (inclusion A) = Rep.relax A.equations := by
  apply (Rep.relations A.equations).hom_ext
  intro M
  rw [AddMonoidHom.comp_apply, inclusion_cls, detect_cls, euler_stalk, Rep.relax_cls]
  simp [signed]

theorem inclusion_injective : Injective (inclusion A) := by
  intro x y h
  apply Rep.relax_injective A.equations
  rw [← detect_inclusion A, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h]

/-- The stalk equivalence for arbitrary positive forms, on the strict presentation. -/
def stalkEquiv : Rep.K₀ A.equations ≃+ K₀ A :=
  AddEquiv.ofBijective (inclusion A) ⟨inclusion_injective A, inclusion_surjective A⟩

theorem stalkEquiv_cls (M : A.Heart) : stalkEquiv A (Rep.cls M) = cls (stalk 0 M) :=
  inclusion_cls M

theorem detect_injective : Injective (detect A) := by
  intro x y h
  obtain ⟨u, rfl⟩ := inclusion_surjective A x
  obtain ⟨v, rfl⟩ := inclusion_surjective A y
  change ((detect A).comp (inclusion A)) u = ((detect A).comp (inclusion A)) v at h
  rw [detect_inclusion] at h
  exact congrArg (inclusion A) (Rep.relax_injective _ h)

/-- Coordinates of a bounded object on the simple basis. -/
def coordinates : K₀ A ≃+ (Rep.Irr A.equations →₀ ℤ) :=
  (stalkEquiv A).symm.trans (Rep.kZeroEquiv A.equations)

theorem coordinates_stalk {M : A.Heart} (h : M.Simple) :
    coordinates A (cls (stalk 0 M)) = Finsupp.single (Rep.label h) 1 := by
  rw [← stalkEquiv_cls, coordinates, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact Rep.simple_basis h

/-- The same equivalence from tensor-valued flat connections on A¹. -/
def fromHeart : Point.K₀ A.d₁ A.μ₁ ≃+ K₀ A :=
  (Point.repEquiv (Pi.basisFun k ι) A.d₁ A.μ₁).trans (stalkEquiv A)

theorem fromHeart_cls (M : Point.Connection A.d₁ A.μ₁) :
    fromHeart A (Point.cls M) = cls (stalk 0 (Point.toRep (Pi.basisFun k ι) M)) := by
  change stalkEquiv A (Point.toRepMap _ _ _ (Point.cls M)) = _
  rw [Point.toRepMap_cls, stalkEquiv_cls]

end CohesiveK.Bounded
