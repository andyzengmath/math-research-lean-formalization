module

public import GlobalResolutions.BarInput
public import GlobalResolutions.BarOperationGrading
public import GlobalResolutions.BarSeriesGrading
public import GlobalResolutions.BarChangedDegree

@[expose] public section

/-!
# Matrix shifts on the input side of the bar identity

Each marked operation adds one to the output degree. Its replacement
crosses exactly the objects crossed by its operands, so the total
object displacement is the original arity.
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

theorem refined_mem_shift (u : Refined p k o.removed) :
    o.refined m f u x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [refined]
  refine Submodule.smul_mem _ _ ?_
  have h := expanded_mem_shift (o.shift_inputs m f hf hs hx u.1.change) ⟨u.1.result, u.2⟩
  rwa [Change.sum_steps, outputDegree_new] at h

theorem term_mem_shift (z : Position k o.removed) :
    o.term m f z x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [term_eq_sum]
  exact Submodule.sum_mem _ fun a _ => o.refined_mem_shift m f hf hs hx ⟨z, a⟩

theorem group_mem_shift (j : Counts k) :
    o.group m f j x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [group]
  exact Submodule.sum_mem _ fun i _ => o.term_mem_shift m f hf hs hx ⟨j, i⟩

theorem total_mem_shift :
    o.total m f x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [total]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  have h := series_mem_shift (o.shift_inputs m f hf hs hx c)
  rwa [c.sum_steps, outputDegree_new] at h

end GlobalResolutions.Kernel.Bar.Operation
