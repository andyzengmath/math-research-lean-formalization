module

public import GlobalResolutions.MCScalarValues

@[expose] public section

/-! Pointwise evaluation of the degree-one component as a linear functional. -/

noncomputable section

namespace GlobalResolutions.Kernel.CE

open Bar

variable {X : Type*} {p : ℕ}

/-- A one-form has one alternating slot. For the zero-simplex the
space of directions is zero and there is no degree-one component. -/
def direction (x : X) (t : ordered p) :
    ScalarSlice.Space x p →+ (Times p →ₗ[ℝ] ℝ) :=
  if h : 1 < p + 1 then
    { toFun := fun a => (AlternatingMap.ofSubsingleton ℝ (Times p) ℝ (0 : Fin 1)).symm
        (ScalarSlice.eval ⟨1, h⟩ t a).toAlternatingMap
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  else 0

theorem direction_apply (x : X) (t : ordered p) (a : ScalarSlice.Space x p) (v : Times p) :
    direction x t a v = ScalarSlice.oneValue x t v a := by
  cases p <;> rfl

end GlobalResolutions.Kernel.CE
