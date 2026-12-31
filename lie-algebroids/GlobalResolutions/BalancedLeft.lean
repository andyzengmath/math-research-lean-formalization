module

public import GlobalResolutions.BalancedInterchange
public import GlobalResolutions.BalancedConnection

@[expose] public section

/-!
# The extended connection in forms-first coordinates

The formulas work along any linear equivalence with the interchange law.
For the ordinary tensor of target forms and coefficients the equivalence
is formsFirst.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M L : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup L] [Module ℝ L]
  {α : RingGrade A} {β : RingGrade B} {V : Right α M}
  (f : ScalarMap α β) (p : Extension V f ≃ₗ[ℝ] L)
  {d : Differential α} (D : Connection V d) (e : Differential β) (h : f.Commutes d e)

def leftD : L →ₗ[ℝ] L :=
  conjugate p p (extendConnection f D e h).toLinearMap

theorem leftD_gen {i : ℤ} {x : M} (hx : x ∈ V.grade.part i) (b : B) :
    leftD f p D e h (p (gen V f x b)) =
      p (gen V f (D.toLinearMap x) b) + koszul i • p (gen V f x (e.toLinearMap b)) := by
  rw [leftD, conjugate_apply, extendConnection_gen f D e h hx, map_add, map_zsmul]

theorem leftD_square (z : L) : leftD f p D e h (leftD f p D e h z) = 0 :=
  conjugate_square p (extendConnection f D e h).square z

theorem leftD_degree {i : ℤ} {z : L} (hz : z ∈ ((totalGrade V f).transfer p).part i) :
    leftD f p D e h z ∈ ((totalGrade V f).transfer p).part (i + 1) :=
  conjugate_degree p p (G := totalGrade V f) (J := totalGrade V f)
    (extendConnection f D e h).degree hz

theorem leftD_leibniz [Module B L] (hp : Interchanges (extend V f) p)
    {j : ℤ} {b : B} (hb : b ∈ β.grade.part j) (z : L) :
    leftD f p D e h (b • z) = e.toLinearMap b • z + koszul j • b • leftD f p D e h z :=
  hp.leibniz (extendConnection f D e h) hb z

end GlobalResolutions.Kernel.Balanced
