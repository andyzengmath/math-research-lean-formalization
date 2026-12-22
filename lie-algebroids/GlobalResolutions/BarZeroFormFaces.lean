module

public import GlobalResolutions.BarZeroForm
public import GlobalResolutions.BarActualValues
public import GlobalResolutions.BarTargetCochain

@[expose] public section

/-!
# Taylor values of a zero-form input

These are the two slot formulas used for the change of frame in Lemma 9.6.
The function can vary with both the external parameter and the simplex
point. Its value on a vertex survives exactly in arity one.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

section Positive

variable (m : Fin k → ℤ) {f : Input k → Forms E A p}
    (i : Fin k) (h : ZeroFormAt (f (.inr i)) x)

/-- Positive simplex degree, with the notation of the original integral series. -/
theorem taylor_zeroForm {d : ℕ} (m : Fin k → ℤ)
    {g : Input k → Forms E A (d + 1)} (i : Fin k) (hg : ZeroFormAt (g (.inr i)) x) :
    taylor m g x = 0 :=
  series_zeroForm m (f := g) i hg (Nat.succ_pos _)

include h

/-- The original integral series on the restriction, before any extension
to the noninjective simplices of the representable. -/
theorem taylor_zeroForm_face {d : ℕ} (e : Face p (d + 1)) :
    taylor m (fun j => e.pull (f j)) x = 0 :=
  taylor_zeroForm m (g := fun j => e.pull (f j)) i (h.pull e)

/-- Vanishing on all positive degrees of the auxiliary cochain. -/
theorem faceSeries_zeroForm_positive (d : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋d + 1⦌) :
    (faceSeries m f x).val (d + 1) σ = 0 := by
  rw [faceSeries, Face.onFaces]
  dsimp only
  split
  · exact taylor_zeroForm_face m i h _
  · rfl

/-- A zero-form kills every higher Taylor map, in every component. -/
theorem faceSeries_zeroForm_higher (hk : 2 ≤ k) : faceSeries m f x = 0 := by
  refine Face.ext_normalized (faceSeries_normalized _ _ _) Raw.Cochain.Normalized.zero ?_
  intro q e
  cases q with
  | zero => exact faceSeries_vertex_higher m f x e hk
  | succ d => exact faceSeries_zeroForm_positive m i h d _

end Positive

/-- The unary Taylor map of a function is its restriction to the vertices. -/
theorem faceSeries_zeroForm_unary (m : Fin 1 → ℤ) {f : Input 1 → Forms E A p}
    (h : ZeroFormAt (f (.inr 0)) x) :
    faceSeries m f x =
      ⟨fun q σ => if q = 0 then f (.inr 0) 0 (x, vertex (σ 0)) ![] else 0⟩ := by
  refine Face.ext_normalized (faceSeries_normalized _ _ _) (fun _ _ _ => rfl) ?_
  intro q e
  cases q with
  | zero => exact faceSeries_vertex_unary m f x e
  | succ d => exact faceSeries_zeroForm_positive m 0 h d _

end GlobalResolutions.Kernel.Bar
