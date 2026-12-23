import Hopf.Angles

/-!
# The two coefficient rows in Lemma 5.3

The four entries of the rotation data are independent until the transport step.
-/

namespace Hopf.Ambient.Article

open Rotation

noncomputable section

/-- The two left sides of (5.9) minus their right sides, in the paper's normalization. -/
def rotationResiduals (C S x p y q : ℝ) : ℝ × ℝ :=
  let c : Jet ℝ := ⟨C, -S, -C⟩
  let s : Jet ℝ := ⟨S, C, -S⟩
  let w := fourW c s
  let h := twoH c
  (lin x p y q w / 4 - flux x p y q h,
    (flux x p y q w - vv x y h) / 2)

/-- The rows in the proof of Lemma 5.3, evaluated on arbitrary data in the order x, p, y, q. -/
theorem rotationResiduals_matrix (C S x p y q : ℝ) (circle : C ^ 2 + S ^ 2 = 1) :
    rotationResiduals C S x p y q =
      ((-S * (1 + 4 * C)) * x + (4 * C + 4 * C ^ 2) * p +
          (-3 * C * S) * y + (-1 - 4 * C - 3 * C ^ 2) * q,
        (C + 2 * C ^ 2) * x + (2 * S * C) * p + (-2 * C - C ^ 2) * y + (S * C) * q) := by
  simp only [rotationResiduals, lin, flux, vv, fourW, twoH, jet_add, jet_neg, jet_sub,
    jet_mul, jet_num, Prod.mk.injEq]
  constructor
  · linear_combination -q * circle
  · linear_combination -y * circle

/-- The two transport relations (5.10) annihilate both rows everywhere on the unit circle. -/
theorem rotationResiduals_transport (C S x p y q : ℝ) (circle : C ^ 2 + S ^ 2 = 1)
    (hy : y = C * x + S * p) (hq : q = -S * x + C * p) :
    rotationResiduals C S x p y q = (0, 0) := by
  rw [rotationResiduals_matrix C S x p y q circle, hy, hq]
  simp only [Prod.mk.injEq]
  constructor
  · linear_combination -3 * C * p * circle
  · linear_combination -C * x * circle

end

end Hopf.Ambient.Article
