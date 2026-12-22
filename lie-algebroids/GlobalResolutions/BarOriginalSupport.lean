module

public import GlobalResolutions.BarOriginalInputs
public import GlobalResolutions.BarInputSupport

@[expose] public section

/-!
# Matrix shifts before combining the original degree choices

Fixing the ordinary degree of each operand still gives the same object
and internal shifts. This applies to every original word and position
before any cancellation between its components.
-/

open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Operation

variable {p k l : ℕ} {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {obj : n → Fin (l + 1)} {grade : n → ℤ}
    {P : Set E} {x : E} (o : Operation) (m : Fin k → ℤ)
    (f : Input k → Forms E (Matrix n n ℝ) p)
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)
    (hs : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)

include hf hs hx

theorem component_mem_shift (u : Refined p k o.removed) (s : o.Parts p) :
    o.component m f u s x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [component]
  refine Submodule.smul_mem _ _ ?_
  have h := expanded_mem_shift (o.shift_pieceInputs m f hf hs hx u.1.change s)
    ⟨u.1.result, u.2⟩
  rwa [Change.sum_steps, outputDegree_new] at h

theorem originalPart_mem_shift (u : Original p k o.removed) (a : Fin (p + 1)) :
    o.originalPart m f u a x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  dsimp only [originalPart]
  exact o.component_mem_shift m f hf hs hx _ _

theorem original_mem_shift (u : Original p k o.removed) :
    o.original m f u x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [original]
  exact Submodule.sum_mem _ fun a _ => o.originalPart_mem_shift m f hf hs hx u a

theorem originalGroup_mem_shift (z : ExpansionIndex p k) :
    o.originalGroup m f z x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [originalGroup]
  exact Submodule.sum_mem _ fun i _ => o.original_mem_shift m f hf hs hx ⟨⟨z.1, i⟩, z.2⟩

end GlobalResolutions.Kernel.Bar.Operation
