module

public import GlobalResolutions.BarTaylorUnit
public import GlobalResolutions.BarFramedEquations

@[expose] public section

/-!
# Unit and twisting cochain on the representable

The vertex unit is closed for the framed twisting cochain. The object
itself has the summand identity on degenerate edges. The latter assertion
here concerns the zero extension from the injective faces.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff)

namespace GlobalResolutions.Kernel.Bar

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]

theorem objectCochain_degenerate (obj : n → Fin (l + 1)) (path : Fin (k + 1) → Fin (l + 1))
    (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) (a : Fin (k + 1))
    (q : ℕ) (i : Fin (q + 1)) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (objectCochain obj path f x a).val (q + 1) ((Δ[p] : SSet.{0}).σ i σ) =
      if q = 0 then projector obj (path a) else 0 := by
  rw [objectCochain, Raw.Cochain.add_val, objectFaceSeries, faceSeries_normalized _ _ _ q i σ,
    add_zero]
  cases q <;> rfl

theorem objectCochain_strictUnit (obj : n → Fin 1) (path : Fin (k + 1) → Fin 1)
    (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) (a : Fin (k + 1)) :
    (objectCochain obj path f x a).StrictUnit := by
  constructor
  · intro σ
    rw [objectCochain_degenerate obj path f x a 0, ite_eq_left rfl, projector_singleton]
  · intro q i σ
    exact objectCochain_degenerate obj path f x a (q + 1) i σ

variable {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} {x : E}

/-- The word identities here are used only to construct the twisting. -/
theorem FramedAt.taylor_identity_closed (h : FramedAt obj grade path m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hflat : FlatAt f x) (a : Fin (k + 1))
    (hw : FaceWordIdentities (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl a)) x) :
    letI := matrixCoeff ℝ grade
    let w := h.twisting hf hP hx hflat a hw
    (Raw.algebra (Δ[p] : SSet.{0}) (Matrix n n ℝ)).D w w 0
      (faceSeries 0 (unaryConstant (f (.inl a)) (projector obj (path a))) x) = 0 := by
  let _ := matrixCoeff ℝ grade
  rw [faceSeries_identity]
  exact projectorVertex_closed grade (h.twisting hf hP hx hflat a hw) (h.objectCochain_block a)

end GlobalResolutions.Kernel.Bar
