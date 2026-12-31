module

public import GlobalResolutions.FunctionCancel

@[expose] public section

/-!
# The endpoint signs in the suspended word

The left endpoint sees an empty suspended prefix. The right endpoint
retains the entire prefix degree.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A] {P : Set E} {x : E}
    (l r : List (Letter E A d)) (t : ℤ) (g : Forms E A (d + 1))

omit [CompleteSpace A] in
private theorem endpoint_signs (b p t : ℤ) (s u d : ℕ) (a c : A) (hp : s = 0 → p = 0) :
    (-1 : ℝ) ^ (b + p) •
      ((if s = 0 then -((-1 : ℝ) ^ (t + t * ((d : ℤ) + 1)) • a) else 0) -
        (if u = 0 then -c else 0)) =
      -((if s = 0 then (-1 : ℝ) ^ (b + t + t * ((d : ℤ) + 1)) • a else 0) +
        (if u = 0 then (-1 : ℝ) ^ (b + 1 + p) • c else 0)) := by
  have hn : (-1 : ℝ) ≠ 0 := by simp
  rw [smul_sub, sub_eq_add_neg, neg_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · split
    · rename_i he
      rw [hp he, add_zero, smul_neg, smul_smul, ← zpow_add₀ hn, add_assoc]
    · rw [smul_zero, neg_zero]
  · split
    · rw [show b + 1 + p = b + p + 1 by omega,
        zpow_add₀ hn (b + p), zpow_one, mul_neg_one, neg_smul, smul_neg]
    · rw [smul_zero]

theorem marked_products (hg : SmoothForms P g) (hw : regular P (l ++ r)) (hx : x ∈ P)
    (hdeg : l = [] → ord (degrees r) = r.length + d) (b p : ℤ) (hp : l.length = 0 → p = 0) :
    (-1 : ℝ) ^ (b + p) •
      (suspended (l ++ derived t g :: r) x + preceding suspended l r t g x -
        (-1 : ℝ) ^ t • following suspended l r t g x) =
      -((if l.length = 0 then
          (-1 : ℝ) ^ (b + t + t * ((d : ℤ) + 1)) •
            (g 0 (x, 0) ![] * suspended r x)
        else 0) +
        (if r.length = 0 then
          (-1 : ℝ) ^ (b + 1 + p) • (suspended l x * g 0 (x, 1) ![])
        else 0)) := by
  rw [← endpoint_signs b p t l.length r.length d _ _ hp,
    ← upper_preceding l r t g hw hx hdeg, ← lower_following l r t g hw hx,
    suspended_derived l r t g hg hw hx,
    smul_sub _ (wall (l ++ r) l.length l.length (g 0) x)]
  congr 1
  abel

end GlobalResolutions.Kernel.Bar.FunctionWord
