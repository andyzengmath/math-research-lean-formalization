module

public import GlobalResolutions.BarZeroForm
public import GlobalResolutions.BarDifferential
public import GlobalResolutions.BarProduct

@[expose] public section

/-!
# A constant zero-form in the source algebra

The graded product of a constant degree-zero element with a relative
form is ordinary multiplication of the coefficients, in the indicated
order. In particular a summand identity acts only on its own block.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p q : ℕ}

/-- A coefficient, constant in the parameter and simplex variables. -/
def constantForm (E : Type*) (p : ℕ) (u : A) : Forms E A p :=
  Fin.cases (motive := fun i => Form E A p i.val)
    (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Times p) (Fin 0) u)
    (fun _ => 0)

@[simp] theorem constantForm_zero (u : A) (z : E × Times p) (v : Fin 0 → Times p) :
    constantForm E p u 0 z v = u := rfl

theorem constantForm_of_ne (u : A) {d : Fin (p + 1)} (hd : d ≠ 0) :
    constantForm E p u d = 0 := by
  cases d using Fin.cases with
  | zero => contradiction
  | succ d => rfl

theorem constantForm_zeroFormAt (u : A) (x : E) : ZeroFormAt (constantForm E p u) x :=
  fun _ hd _ _ => congrFun (constantForm_of_ne u hd) _

theorem Face.pull_constantForm (e : Face p q) (u : A) :
    e.pull (constantForm E p u) = constantForm E q u := by
  funext d z
  cases d using Fin.cases with
  | zero =>
    ext v
    rfl
  | succ d =>
    have hn : d.succ.castLE (Nat.succ_le_succ e.dim_le) ≠ 0 :=
      fun h => Nat.succ_ne_zero d.val (congrArg Fin.val h)
    ext v
    rw [pull, pullForm, constantForm_of_ne u hn]
    rfl

theorem smoothForms_constantForm [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (u : A) : SmoothForms P (constantForm E p u) := by
  intro d
  cases d using Fin.cases with
  | zero =>
    intro y _
    exact ⟨Set.univ, constantForm E p u 0, isOpen_univ, Set.mem_univ _,
      contDiffOn_const, fun _ _ => rfl⟩
  | succ d => exact smoothForm_zero

theorem differential_constantForm (u : A) : differential (constantForm E p u) = 0 := by
  funext d
  cases d using Fin.cases with
  | zero => rfl
  | succ i =>
    funext z
    have he (d : Fin (p + 1)) :
        (fun t => constantForm E p u d (z.1, t)) = fun _ => constantForm E p u d z := by
      cases d using Fin.cases <;> rfl
    simp [differential_succ, exteriorDerivative, he, extDerivWithin]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

variable (u : A) (f : Forms E A p) (d : Fin (p + 1)) (y : E × Times p) (v : Fin d.val → Times p)

theorem product_constantForm (m : ℤ) :
    product m f (constantForm E p u) d y v = f d y v * u := by
  rw [product_eq_sum, Finset.sum_apply, Fintype.sum_eq_single (d, 0)]
  · exact productPiece_zero_right m f _ d y v
  intro s hs
  by_cases he : s.1.val + s.2.val = d.val
  · have hn : s.2 ≠ 0 := by
      intro h
      apply hs
      exact Prod.ext (Fin.ext (by simpa [h] using he)) h
    ext z w
    rw [productPiece_apply _ _ _ _ _ he, constantForm_of_ne _ hn]
    simp [wedge_apply]
  · exact productPiece_off m f _ _ _ he

theorem constantForm_product :
    product 0 (constantForm E p u) f d y v = u * f d y v := by
  rw [product_eq_sum, Finset.sum_apply, Fintype.sum_eq_single (0, d)]
  · rw [productPiece_zero_left, zero_mul, zpow_zero, one_smul]
    rfl
  intro s hs
  by_cases he : s.1.val + s.2.val = d.val
  · have hn : s.1 ≠ 0 := by
      intro h
      apply hs
      exact Prod.ext h (Fin.ext (by simpa [h] using he))
    ext z w
    rw [productPiece_apply _ _ _ _ _ he, constantForm_of_ne _ hn]
    simp [wedge_apply]
  · exact productPiece_off 0 _ f _ _ he

end GlobalResolutions.Kernel.Bar
