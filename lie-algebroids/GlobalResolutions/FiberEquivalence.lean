module

public import GlobalResolutions.FiberReconstruction

@[expose] public section

/-!
# Equivalence from directional tests

The scalar range test for each contraction supplies the inverse to
evaluation. The tensor returned by this inverse has all the prescribed
values, including the evaluations at boundary points.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A X T G M U : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [Module.Finite A G] [Module.Projective A G] [AddCommGroup M] [Module A M]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ}
    (χ : X → T → A →+* ℝ) (w : X → T → M →+ (U [⋀^Fin k]→L[ℝ] ℝ))
    (hw : ∀ x t (a : A) m v, w x t (a • m) v = χ x t a * w x t m v)
    (he : ∀ m n, (∀ x t v, w x t m v = w x t n v) → m = n)

include he in
theorem evaluate_injective : Function.Injective (evaluate (G := G) χ w hw) := by
  intro z z' h
  apply (tensorPair A G M).injective
  apply LinearMap.ext
  intro l
  apply he
  intro x t v
  rw [← contract_evaluate χ w hw, ← contract_evaluate χ w hw, h]

variable {smooth : FiberForm χ G U k → Prop}
    (hs : ∀ b, (∀ l, ∃ m, ∀ x t v, w x t m v = contract b l x t v) ↔ smooth b)

include hs in
theorem smooth_evaluate (z : G ⊗[A] M) : smooth (evaluate χ w hw z) :=
  (hs _).mp fun l => ⟨tensorPair A G M z l, fun x t v => (contract_evaluate χ w hw z l x t v).symm⟩

def evaluateEquiv : G ⊗[A] M ≃ { b : FiberForm χ G U k // smooth b } := by
  let f (z : G ⊗[A] M) : { b : FiberForm χ G U k // smooth b } :=
    ⟨evaluate χ w hw z, smooth_evaluate χ w hw hs z⟩
  refine Equiv.ofBijective f ⟨fun _ _ h =>
    evaluate_injective χ w hw he (congrArg Subtype.val h), ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨z, hz, _⟩ := (existsUnique_iff χ w hw he b).mpr ((hs b).mpr hb)
  exact ⟨z, Subtype.ext hz⟩

end GlobalResolutions.Kernel.CE.FiberForm
