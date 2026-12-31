module

public import GlobalResolutions.ProjectedAction

@[expose] public section

/-!
# The differential between operators on projected forms
-/

open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {P U V U' V' : Forms E R p}

theorem EqOnSlice.add (h : EqOnSlice x U U') (g : EqOnSlice x V V') :
    EqOnSlice x (U + V) (U' + V') := by
  intro d t ht
  simp only [Pi.add_apply, h d t ht, g d t ht]

theorem EqOnSlice.sub (h : EqOnSlice x U U') (g : EqOnSlice x V V') :
    EqOnSlice x (U - V) (U' - V') := by
  intro d t ht
  simp only [Pi.sub_apply, h d t ht, g d t ht]

theorem EqOnSlice.smul (h : EqOnSlice x U U') (c : ℝ) :
    EqOnSlice x (c • U) (c • U') := by
  intro d t ht
  simp only [Pi.smul_apply, h d t ht]

theorem Fixed.sub (h : Fixed x P U) (g : Fixed x P V) : Fixed x P (U - V) := by
  intro d t ht v
  rw [Pi.sub_apply, Pi.sub_apply, sub_apply, mul_sub, h d t ht v, g d t ht v]

/-- The commutator differential with target D and source F. -/
def commutator (m : ℤ) (D Φ F : Forms E R p → Forms E R p) (U : Forms E R p) : Forms E R p :=
  D (Φ U) - (-1 : ℝ) ^ m • Φ (F U)

end GlobalResolutions.Kernel.Bar.Projected
