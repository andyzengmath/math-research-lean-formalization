module

public import GlobalResolutions.AffineExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# The positive affine group and its action

The open half-plane a > 0 has global coordinates (log a, b). Smoothness
in this chart is equivalent to smoothness of the two matrix entries.
-/

open scoped Matrix ContDiff

noncomputable section

namespace GlobalResolutions.Affine

@[ext] structure PosAff where
  a : ℝ
  b : ℝ
  pos : 0 < a

namespace PosAff

instance : Group PosAff where
  one := ⟨1, 0, one_pos⟩
  mul g f := ⟨g.a * f.a, g.a * f.b + g.b, mul_pos g.pos f.pos⟩
  inv g := ⟨g.a⁻¹, -(g.a⁻¹ * g.b), inv_pos.mpr g.pos⟩
  mul_assoc g f k := by
    apply PosAff.ext
    · exact mul_assoc g.a f.a k.a
    · change g.a * f.a * k.b + (g.a * f.b + g.b) = g.a * (f.a * k.b + f.b) + g.b
      ring
  one_mul g := by
    apply PosAff.ext
    · exact one_mul g.a
    · exact (add_zero _).trans (one_mul g.b)
  mul_one g := by
    apply PosAff.ext
    · exact mul_one g.a
    · change g.a * 0 + g.b = g.b
      rw [mul_zero, zero_add]
  inv_mul_cancel g := by
    apply PosAff.ext
    · exact inv_mul_cancel₀ g.pos.ne'
    · exact add_neg_cancel _

@[simp] theorem one_a : (1 : PosAff).a = 1 := rfl
@[simp] theorem one_b : (1 : PosAff).b = 0 := rfl
@[simp] theorem mul_a (g f : PosAff) : (g * f).a = g.a * f.a := rfl
@[simp] theorem mul_b (g f : PosAff) : (g * f).b = g.a * f.b + g.b := rfl
@[simp] theorem inv_a (g : PosAff) : g⁻¹.a = g.a⁻¹ := rfl
@[simp] theorem inv_b (g : PosAff) : g⁻¹.b = -(g.a⁻¹ * g.b) := rfl

instance : MulAction PosAff Plane where
  smul g m := (g.a * m.1 + g.b * m.2, m.2)
  one_smul m := by
    change ((1 : ℝ) * m.1 + 0 * m.2, m.2) = m
    simp
  mul_smul g f m := by
    change ((g * f).a * m.1 + (g * f).b * m.2, m.2) =
      (g.a * (f.a * m.1 + f.b * m.2) + g.b * m.2, m.2)
    simp only [mul_a, mul_b, Prod.mk.injEq, and_true]
    ring

theorem act (g : PosAff) (m : Plane) : g • m = (g.a * m.1 + g.b * m.2, m.2) := rfl

def matrix (g : PosAff) : Mat₂ := !![g.a, g.b; 0, 1]

theorem matrix_injective : Function.Injective matrix := by
  intro g f e
  exact PosAff.ext (congrArg (fun M : Mat₂ => M 0 0) e) (congrArg (fun M : Mat₂ => M 0 1) e)

theorem matrix_mul (g f : PosAff) : matrix (g * f) = matrix g * matrix f := by
  simp [matrix]

theorem matrix_one : matrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem matrix_act (g : PosAff) (m : Plane) :
    matrix g *ᵥ ![m.1, m.2] = ![(g • m).1, (g • m).2] := by
  ext i
  fin_cases i <;> simp [matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, act]

def coordinates : PosAff ≃ Plane where
  toFun g := (Real.log g.a, g.b)
  invFun p := ⟨Real.exp p.1, p.2, Real.exp_pos _⟩
  left_inv g := PosAff.ext (Real.exp_log g.pos) rfl
  right_inv p := Prod.ext (Real.log_exp p.1) rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth families in the positive affine group. -/
def Smooth (g : E → PosAff) : Prop :=
  ContDiff ℝ ∞ (fun t => (g t).a) ∧ ContDiff ℝ ∞ (fun t => (g t).b)

theorem smooth_iff (g : E → PosAff) :
    Smooth g ↔ ContDiff ℝ ∞ (fun t => coordinates (g t)) := by
  constructor
  · rintro ⟨ha, hb⟩
    exact (ha.log fun t => (g t).pos.ne').prodMk hb
  · intro h
    have hx : ContDiff ℝ ∞ (fun t => Real.exp (Real.log (g t).a)) := h.fst.exp
    exact ⟨by simpa only [Real.exp_log (g _).pos] using hx, h.snd⟩

theorem smooth_const (g : PosAff) : Smooth (fun _ : E => g) :=
  ⟨contDiff_const, contDiff_const⟩

theorem Smooth.mul {g f : E → PosAff} (hg : Smooth g) (hf : Smooth f) :
    Smooth (fun t => g t * f t) :=
  ⟨hg.1.mul hf.1, (hg.1.mul hf.2).add hg.2⟩

theorem Smooth.inv {g : E → PosAff} (hg : Smooth g) : Smooth (fun t => (g t)⁻¹) := by
  have ha := hg.1.inv (fun t => (g t).pos.ne')
  exact ⟨ha, (ha.mul hg.2).neg⟩

theorem Smooth.act {g : E → PosAff} {m : E → Plane} (hg : Smooth g)
    (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (fun t => g t • m t) :=
  ((hg.1.mul hm.fst).add (hg.2.mul hm.snd)).prodMk hm.snd

end PosAff
end GlobalResolutions.Affine
