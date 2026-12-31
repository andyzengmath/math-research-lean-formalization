module

public import GlobalResolutions.ScalarSliceEvaluation
public import GlobalResolutions.ScalarSlicePullback
public import GlobalResolutions.BalancedBaseGrade

@[expose] public section

/-!
# Point evaluation and dimension zero

Evaluation of the zero-form is a dg algebra map to the reals. In dimension
zero it identifies the entire slice algebra with the reals.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {x : E} {p q : ℕ} {U : Forms E ℝ p}

theorem algebraMap_eq (x : E) (p : ℕ) (c : ℝ) :
    algebraMap ℝ (Space x p) c = ofForm (smooth_constant x p c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  change c • ofForm (smooth_constant x p 1) = _
  rw [← ofForm_smul]
  apply ofForm_congr
  funext k y
  apply ContinuousAlternatingMap.ext
  intro v
  cases k using Fin.cases with
  | zero => exact mul_one c
  | succ k =>
    rw [Pi.smul_apply, Pi.smul_apply, constantForm_of_ne _ (Fin.succ_ne_zero k),
      constantForm_of_ne _ (Fin.succ_ne_zero k)]
    simp

theorem d_constant (x : E) (p : ℕ) (c : ℝ) : d x p (algebraMap ℝ (Space x p) c) = 0 := by
  rw [algebraMap_eq, d_ofForm, ← ofForm_zero x p]
  exact ofForm_congr (differential_constantForm c)

def realD : Balanced.Differential (Balanced.RingGrade.base ℝ) where
  toLinearMap := 0
  degree _ := zero_mem _
  square _ := rfl
  leibniz _ _ := by simp

def point (x : E) (t : ordered p) :
    Balanced.ScalarMap (ringGrade x p) (Balanced.RingGrade.base ℝ) where
  hom := AlgHom.ofLinearMap
    { toFun := fun a : Space x p => eval 0 t a ![]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    rfl (fun a b => eval_mul_zero a b t)
  preserves := by
    intro i a ha
    change eval 0 t a ![] ∈ Balanced.basePart ℝ i
    by_cases h : i = 0
    · simp [Balanced.basePart, h]
    · have hz := ha 0 (Ne.symm h) t
      rw [Balanced.basePart, ite_eq_right h, Submodule.mem_bot, hz]
      rfl

theorem point_apply (t : ordered p) (a : Space x p) : (point x t).hom a = eval 0 t a ![] :=
  rfl

theorem point_commutes (x : E) (t : ordered p) : (point x t).Commutes (dg x p) realD := by
  intro a
  change eval 0 t (d x p a) ![] = 0
  rw [eval_d_zero]
  rfl

theorem point_pullback (σ : SimplexMap p q) (t : ordered q) (a : Space x p) :
    (point x t).hom ((pullback σ x).hom a) =
      (point x ⟨σ.map t, σ.mapsTo_ordered t.property⟩).hom a := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [pullback_ofForm, point_apply, point_apply, eval_ofForm, eval_ofForm]
  exact σ.pull_zero U x t

theorem point_bijective (x : E) (t : ordered 0) :
    Function.Bijective (point x t).hom := by
  constructor
  · intro a b hab
    apply ext
    intro k u
    rw [show k = 0 by omega, Subsingleton.elim u t]
    apply ContinuousAlternatingMap.ext
    intro v
    have he : v = ![] := Subsingleton.elim (α := Fin 0 → Times 0) _ _
    rw [he]
    exact hab
  · exact fun c => ⟨algebraMap ℝ (Space x 0) c, (point x t).hom.commutes c⟩

theorem d_dimension_zero (a : Space x 0) : d x 0 a = 0 := by
  apply ext
  intro k t
  rw [show k = 0 by omega, map_zero, eval_d_zero]

end GlobalResolutions.Kernel.Bar.ScalarSlice
