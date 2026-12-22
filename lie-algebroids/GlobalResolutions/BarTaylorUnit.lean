module

public import GlobalResolutions.BarIdentityForm
public import GlobalResolutions.BarVertexProjector
public import GlobalResolutions.BarZeroFormFaces

@[expose] public section

/-!
# Strict units of the Taylor series

The unary series sends the identity of a summand to its vertex projector.
A word of length at least two with an identity slot has zero value.
Both statements hold before invoking the bar equations.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff Cochain)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]

/-- In a varying frame it suffices to know the identity on the parameter
slice. Only the vertex values of its degree-zero component enter. -/
theorem faceSeries_identity_of_slice (m : Fin 1 → ℤ)
    {f : Input 1 → Forms E (Matrix n n ℝ) p} {x : E}
    (obj : n → Fin (l + 1)) (a : Fin (l + 1))
    (h : ZeroFormAt (f (.inr 0)) x)
    (hv : ∀ i : Fin (p + 1), f (.inr 0) 0 (x, vertex i) ![] = projector obj a) :
    faceSeries m f x = projectorVertex (Δ[p] : SSet.{0}) obj a := by
  rw [faceSeries_zeroForm_unary m h]
  apply Cochain.ext
  intro q σ
  simp only [projectorVertex, hv]

theorem faceSeries_identity (B : Forms E (Matrix n n ℝ) p)
    (obj : n → Fin (l + 1)) (a : Fin (l + 1)) (x : E) :
    faceSeries 0 (unaryConstant B (projector obj a)) x =
      projectorVertex (Δ[p] : SSet.{0}) obj a :=
  faceSeries_identity_of_slice _ _ _ (constantForm_zeroFormAt _ x) (fun _ => rfl)

theorem faceSeries_identity_singleton (B : Forms E (Matrix n n ℝ) p)
    (obj : n → Fin 1) (a : Fin 1) (x : E) :
    faceSeries 0 (unaryConstant B (projector obj a)) x = 1 := by
  rw [faceSeries_identity, projectorVertex_singleton]

variable {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p} {x : E}

/-- Replace any one input by an identity of total degree zero. The calculation
also works with arbitrary endpoint data in the other slots. -/
theorem faceSeries_update_identity (m : Fin k → ℤ)
    (f : Input k → Forms E (Matrix n n ℝ) p) (i : Fin k)
    (obj : n → Fin (l + 1)) (a : Fin (l + 1)) (x : E) :
    faceSeries (Function.update m i 0)
        (Function.update f (.inr i) (constantForm E p (projector obj a))) x =
      if k = 1 then projectorVertex (Δ[p] : SSet.{0}) obj a else 0 := by
  have h : ZeroFormAt
      (Function.update f (.inr i) (constantForm E p (projector obj a)) (.inr i)) x := by
    rw [Function.update_self]
    exact constantForm_zeroFormAt _ x
  by_cases hk : k = 1
  · subst k
    rw [Fin.eq_zero i] at h ⊢
    rw [ite_eq_left rfl, faceSeries_zeroForm_unary _ h]
    simp only [Function.update_self]
    rfl
  · rw [ite_eq_right hk]
    exact faceSeries_zeroForm_higher _ i h (by
      have := i.isLt
      omega)

/-- The same evaluation for the original Taylor series on the whole simplex. -/
theorem series_update_identity (m : Fin k → ℤ)
    (f : Input k → Forms E (Matrix n n ℝ) p) (i : Fin k)
    (obj : n → Fin (l + 1)) (a : Fin (l + 1)) (x : E) :
    series (Function.update m i 0)
        (Function.update f (.inr i) (constantForm E p (projector obj a))) x =
      if k = 1 ∧ p = 0 then projector obj a else 0 := by
  have h := congrArg (fun V : Cochain (Δ[p] : SSet.{0}) (Matrix n n ℝ) =>
    V.val p (Face.top p)) (faceSeries_update_identity m f i obj a x)
  rw [faceSeries_top] at h
  refine h.trans ?_
  by_cases hk : k = 1
  · simp only [hk, true_and, ite_true, projectorVertex]
  · simp only [hk, false_and, ite_false]
    rfl

/-- Postcompose by the identity of the target and precompose by the
identity of the source, with the actual graded cochain multiplication. -/
theorem FramedAt.taylor_unit_laws (h : FramedAt obj grade path m f x) :
    letI := matrixCoeff ℝ grade
    let e := fun a => faceSeries 0 (unaryConstant (f (.inl a)) (projector obj (path a))) x
    let v := faceSeries m f x
    e (Fin.last k) * v = v ∧ v * e 0 = v := by
  let _ := matrixCoeff ℝ grade
  simp only [faceSeries_identity]
  exact ⟨projectorVertex_mul grade h.faceSeries_block, mul_projectorVertex grade h.faceSeries_block⟩

end GlobalResolutions.Kernel.Bar
