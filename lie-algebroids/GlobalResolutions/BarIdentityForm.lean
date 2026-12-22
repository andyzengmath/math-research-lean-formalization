module

public import GlobalResolutions.BarConstantForm
public import GlobalResolutions.BarFramedInputs
public import GlobalResolutions.BarAlgebraInputForms

@[expose] public section

/-!
# The source identity on one summand

An identity has form degree and total degree zero. Its two endpoints
carry the same structure form. The two graded source products reduce
to the corresponding block actions, so the Hom differential kills it.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k l : ℕ} {E A : Type*} {x : E}

section Unary

variable [NormedRing A] [NormedAlgebra ℝ A]

/-- The same structure form at both ends and a constant unary input. -/
def unaryConstant (B : Forms E A p) (u : A) : Input 1 → Forms E A p :=
  Sum.elim (fun _ => B) (fun _ => constantForm E p u)

theorem smoothForms_unaryConstant [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {B : Forms E A p} (h : SmoothForms P B) (u : A) (i : Input 1) :
    SmoothForms P (unaryConstant B u i) := by
  cases i with
  | inl _ => exact h
  | inr _ => exact smoothForms_constantForm P u

theorem flatAt_unaryConstant {f : Input k → Forms E A p} (h : FlatAt f x)
    (a : Fin (k + 1)) (u : A) : FlatAt (unaryConstant (f (.inl a)) u) x :=
  fun _ => h a

end Unary

variable {n : Type*} [Fintype n] [DecidableEq n] {obj : n → Fin (l + 1)}
    {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {f : Input k → Forms E (Matrix n n ℝ) p} {m : Fin k → ℤ}

/-- Both the row and the column have the chosen label, and the
nonzero entries of its identity have internal degree zero. -/
private theorem identity_support (obj : n → Fin (l + 1)) (grade : n → ℤ) (a : Fin (l + 1))
    (d : Fin (p + 1)) (y : E × Times p) (v : Fin d.val → Times p) (r c : n)
    (hrc : constantForm E p (projector obj a) d y v r c ≠ 0) :
    obj r = a ∧ obj c = a ∧ grade r - grade c = 0 - (d.val : ℤ) := by
  by_cases hd : d = 0
  · subst d
    have h : projector obj a r c ≠ 0 := hrc
    have hb := projector_mem_matrixBlock obj a r c h
    exact ⟨hb.1, hb.2, by simpa using (projector_mem_shift obj grade a r c h).2⟩
  · apply (hrc _).elim
    rw [constantForm_of_ne _ hd]
    rfl

namespace FramedAt

variable (h : FramedAt obj grade path m f x)

include h

theorem unary_identity (a : Fin (k + 1)) :
    FramedAt obj grade (fun _ => path a) 0
      (unaryConstant (f (.inl a)) (projector obj (path a))) x := by
  rintro (i | i) d z hz v r c hrc
  · exact h (.inl a) d z hz v r c hrc
  · exact identity_support obj grade (path a) d (x, z) v r c hrc

/-- Replacing any slot between equal object labels by the identity of
that block respects all degree and support conditions. -/
theorem update_identity (i : Fin k) (hi : path i.succ = path i.castSucc) :
    FramedAt obj grade path (Function.update m i 0)
      (Function.update f (.inr i) (constantForm E p (projector obj (path i.castSucc)))) x := by
  rintro (j | j) d z hz v r c hrc
  · rw [Function.update_of_ne Sum.inl_ne_inr] at hrc
    exact h (.inl j) d z hz v r c hrc
  · by_cases hj : j = i
    · subst j
      rw [Function.update_self] at hrc
      simp only [inputDegree, Sum.elim_inr, Function.update_self, hi]
      exact identity_support obj grade _ d (x, z) v r c hrc
    · rw [Function.update_of_ne (fun e => hj (Sum.inr.inj e))] at hrc
      simp only [inputDegree, Sum.elim_inr, Function.update_of_ne hj]
      exact h (.inr j) d z hz v r c hrc

theorem homDifferential_identity (a : Fin (k + 1)) (d : Fin (p + 1)) {z : Times p}
    (hz : z ∈ ordered p) :
    homDifferential 0 (f (.inl a)) (constantForm E p (projector obj (path a)))
      (f (.inl a)) d (x, z) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hb : f (.inl a) d (x, z) v ∈ matrixBlock obj (path a) (path a) := by
    intro r c hrc
    have hs := h (.inl a) d z hz v r c hrc
    exact ⟨hs.1, hs.2.1⟩
  rw [homDifferential, differential_constantForm, zero_add, zpow_zero,
    Pi.sub_apply, Pi.sub_apply, sub_apply, Pi.smul_apply, Pi.smul_apply, smul_apply,
    one_smul, product_constantForm, constantForm_product,
    mul_projector_of_mem_matrixBlock hb, projector_mul_of_mem_matrixBlock hb, sub_self]
  rfl

end FramedAt

end GlobalResolutions.Kernel.Bar
