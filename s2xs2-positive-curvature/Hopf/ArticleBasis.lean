import Hopf.ArticleChart

/-!
# A tangent basis for an arbitrary linear parametrization
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Normal (Space)

/-- Every injective tangent four-frame gives one of the bases used by the charts. -/
theorem basis_of_frame {p : E} (hp : unitSphereProduct p) (L : Space →L[ℝ] E)
    (hl : Function.Injective L) (ht : ∀ x, tangentAt p (L x)) :
    ∃ B : TangentBasis p, B.embed = L := by
  obtain ⟨B⟩ := tangent_basis hp
  let A := B.recover.comp L
  have hi : Function.Injective A := by
    intro x y he
    apply hl
    exact (B.right (ht x)).symm.trans ((congrArg B.embed he).trans (B.right (ht y)))
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  let T : Space ≃L[ℝ] Space := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨⟨L,T.symm.toContinuousLinearMap.comp B.recover,ht,?_,?_⟩,rfl⟩
  · exact T.symm_apply_apply
  · intro w hw
    let x := T.symm (B.recover w)
    change L x = w
    have he : B.recover (L x) = B.recover w := T.apply_symm_apply _
    exact (B.right (ht x)).symm.trans ((congrArg B.embed he).trans (B.right hw))

end Hopf.Ambient.Article
