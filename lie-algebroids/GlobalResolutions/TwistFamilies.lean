module

public import GlobalResolutions.TwistEstimates
public import GlobalResolutions.TwistObject
public import GlobalResolutions.TwistParameters

@[expose] public section

/-!
# Families of framed object and Taylor components

The identity one-cochain contributes on every edge. The Taylor and
object components have common ambient extensions on parameter charts and
commute with reparameterization. Normality on the chart also gives
compact-uniform convergence with all within derivatives.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E F A : Type*} {k d : ℕ} [NormedRing A] [NormedAlgebra ℝ A]

theorem objectValue_reparam (m : Fin 0 → ℤ) (f : Components (Input 0) E A d)
    (g : F → E) (y : F) :
    objectValue m (reparam f g) y = objectValue m f (g y) := by
  unfold objectValue
  exact congrArg (_ + ·) (tsum_congr fun n => blockTerm_reparam m f g _ y)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A] {P : Set E}

section Object

variable [FiniteDimensional ℝ E] (m : Fin 0 → ℤ) (f : Components (Input 0) E A d) (hf : SmoothPositive P f)

include hf

/-- Starting the object series at length one removes just the excluded
empty word. Its value differs from the full object cochain by the edge unit. -/
theorem objectValue_eq {x : E} (hx : x ∈ P) :
    objectValue m f x = (if d = 0 then 1 else 0) + taylor m f x := by
  let e := (Equiv.funUnique (Fin 1) ℕ).symm
  have h : HasSum (fun n => blockTerm m f (fun _ => n) x) (taylor m f x) := by
    have hj : HasSum (fun j => blockTerm m f j x) (taylor m f x) := by
      rw [taylor_eq_grouped m f hf hx]
      exact hasSum_blocks m f hf hx
    exact e.hasSum_iff.mpr hj
  have hz : blockTerm m f (fun _ => 0) x = 0 := by
    rw [blockTerm, fullWord, ite_eq_right (by decide)]
  rw [objectValue, ← h.tsum_eq, h.summable.tsum_eq_zero_add, hz, zero_add (_ : A)]

theorem extend_object :
    ∃ (U : Set E) (g : E → A), IsOpen U ∧ P ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
      EqOn (objectValue m f) g P := by
  obtain ⟨U, g, hU, hPU, hg, he⟩ := extend_taylor m f hf
  refine ⟨U, fun x => (if d = 0 then 1 else 0) + g x, hU, hPU,
    contDiffOn_const.add hg, ?_⟩
  intro x hx
  rw [objectValue_eq m f hf hx, he hx]

/-- In arity zero the terms are the edge unit followed by the expanded
words of all positive lengths. -/
theorem normal_object_series (hP : UniqueDiffOn ℝ P) :
    Normal P (objectTerm m f) (objectValue m f) :=
  normal_object m f (normal_taylor m f hf hP) hP

end Object

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Q : Set F}

/-- Pullback to another corner chart. The limit is the pullback of the
original Taylor sum, with the derivatives taken on the new chart. -/
theorem normal_reparam (m : Fin k → ℤ) (f : Components (Input k) E A d)
    (hf : SmoothPositive P f) (g : F → E) (hg : MapsTo g Q P)
    (hs : ∀ y ∈ Q, ∃ (U : Set F) (G : F → E), IsOpen U ∧ y ∈ U ∧
      ContDiffOn ℝ ∞ G U ∧ EqOn g G (Q ∩ U)) (hQ : UniqueDiffOn ℝ Q) :
    Normal Q (blockTerm m (reparam f g)) (taylor m f ∘ g) :=
  (normal_taylor m _ (localCoefficients_reparam f g hf hg hs) hQ).congr_total
    (fun y _ => taylor_reparam m f g y)

end GlobalResolutions.Kernel.Twist
