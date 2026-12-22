module

public import GlobalResolutions.BarDifferential

@[expose] public section

/-!
# The original form degree of a differentiated slot

Each input degree contributes at its successor. The top degree contributes
zero after truncation. In positive dimension the zero-form can contribute
to degree one.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℕ}
    (f : Forms E A p)

/-- Retain only the differential of the input component of degree a. -/
def differentialPiece (a : Fin (p + 1)) : Forms E A p :=
  fun c => if h : a.val + 1 = c.val then h ▸ exteriorDerivative (f a) else 0

theorem differentialPiece_degree (a : Fin (p + 1)) (h : a.val + 1 ≤ p) :
    differentialPiece f a ⟨a.val + 1, Nat.lt_succ_of_le h⟩ = exteriorDerivative (f a) := by
  rw [differentialPiece, dite_eq_left rfl]

theorem differentialPiece_apply (a c : Fin (p + 1)) (h : a.val + 1 = c.val)
    (y : E × Times p) (v : Fin c.val → Times p) :
    differentialPiece f a c y v = exteriorDerivative (f a) y (fun i => v (Fin.cast h i)) := by
  rcases c with ⟨n, hn⟩
  change a.val + 1 = n at h
  subst n
  rw [differentialPiece, dite_eq_left rfl]
  rfl

theorem differentialPiece_off (a c : Fin (p + 1)) (h : a.val + 1 ≠ c.val) :
    differentialPiece f a c = 0 := by
  rw [differentialPiece, dite_eq_right h]

@[simp] theorem differentialPiece_zero (a : Fin (p + 1)) : differentialPiece f a 0 = 0 :=
  differentialPiece_off f a 0 (by simp)

theorem differentialPiece_zero_form (f : Forms E A (p + 1)) :
    differentialPiece f 0 (0 : Fin (p + 1)).succ = exteriorDerivative (f 0) :=
  differentialPiece_degree f 0 (by simp)

theorem differentialPiece_above (a : Fin (p + 1)) (h : p < a.val + 1) :
    differentialPiece f a = 0 := by
  funext c
  exact differentialPiece_off f a c (by omega)

@[simp] theorem differentialPiece_last : differentialPiece f (Fin.last p) = 0 :=
  differentialPiece_above f (Fin.last p) (by simp)

theorem differential_eq_sum : differential f = ∑ a, differentialPiece f a := by
  funext c
  rw [Finset.sum_apply]
  cases c using Fin.cases with
  | zero =>
    rw [differential_zero]
    exact (Finset.sum_eq_zero fun a _ => differentialPiece_zero f a).symm
  | succ i =>
    rw [differential_succ, Fintype.sum_eq_single i.castSucc]
    · exact (differentialPiece_degree f i.castSucc i.isLt).symm
    · intro a ha
      exact differentialPiece_off f a i.succ (fun e => ha (Fin.ext (Nat.succ.inj e)))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {f}

theorem SmoothForms.differentialPiece (hf : SmoothForms P f) (a : Fin (p + 1)) :
    SmoothForms P (differentialPiece f a) := by
  rintro ⟨c, hc⟩
  by_cases h : a.val + 1 = c
  · subst c
    rw [Bar.differentialPiece, dite_eq_left rfl]
    exact (hf a).exteriorDerivative
  · rw [differentialPiece_off f a _ h]
    exact smoothForm_zero

end GlobalResolutions.Kernel.Bar
