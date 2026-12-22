module

public import GlobalResolutions.BarEdgeBase
public import GlobalResolutions.BarDifferentialPieces
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Evaluating an edge coefficient at reversed time

The path in the edge integral runs from coordinate one to zero.
In a function slot the time derivative is the negative of the
one-form obtained by relative exterior differentiation.
-/

open Set
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.Edge

private theorem reversed_mem :
    MapsTo (fun s _ => 1 - s) (Icc (0 : ℝ) 1) (ordered 1) := by
  intro s hs
  exact ⟨fun _ _ => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, fun _ _ _ => le_rfl⟩

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {P : Set E} {x : E} {g : Forms E A 1}

theorem continuousOn_factor (hg : SmoothForms P g) (hx : x ∈ P) :
    ContinuousOn (factor g x) (Icc 0 1) := by
  have hc : ContinuousOn (fun z => g 1 (x, z) (fun _ => 1)) (ordered 1) :=
    fun _ hz => (((hg 1).contDiffWithinAt hx hz).differentiableWithinAt (by simp)
      |>.continuousAlternatingMap_apply_const (fun _ => 1)).continuousWithinAt
  exact hc.comp (continuous_pi fun _ => continuous_const.sub continuous_id).continuousOn reversed_mem

/-- The chain rule uses only the derivative within the ordered edge,
including at both endpoints. -/
theorem hasDerivWithinAt_value (hg : SmoothForms P g) (hx : x ∈ P)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (value g x) (-factor (differentialPiece g 0) x s) (Icc 0 1) s := by
  have hp : HasDerivAt (fun u : ℝ => fun _ : Fin 1 => 1 - u) (-1 : Times 1) s :=
    hasDerivAt_pi.mpr fun _ => (hasDerivAt_id' s).const_sub 1
  have h := (((hg 0).contDiffWithinAt hx (reversed_mem hs)).differentiableWithinAt (by simp)
    |>.continuousAlternatingMap_apply_const ![]).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt s hp.hasDerivWithinAt reversed_mem
  rw [map_neg] at h
  unfold factor
  change HasDerivWithinAt _ (-exteriorDerivative (g 0) (x, fun _ => 1 - s) (fun _ => 1)) _ _
  rw [exteriorDerivative_zero_form _ _ (reversed_mem hs)]
  unfold value
  rw [Subsingleton.elim (0 : Fin 0 → Times 1) ![]]
  exact h

theorem continuousOn_letters {k : ℕ} {f : Input k → Forms E A 1}
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)
    (j : Counts k) (v : ℝ → A) (hv : v ∈ letters j f x) :
    ContinuousOn v (Icc 0 1) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact continuousOn_factor (hf i) hx

end GlobalResolutions.Kernel.Bar.Edge
