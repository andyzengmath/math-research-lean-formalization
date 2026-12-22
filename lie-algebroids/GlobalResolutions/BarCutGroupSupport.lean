module

public import GlobalResolutions.BarCutGroup
public import GlobalResolutions.BarCutSupport

@[expose] public section

/-!
# Matrix shifts after collecting all cuts

Every simplex split and every interior word position has the same two
shifts in the original grading. Finite sums over these choices retain
the prescribed block and internal degree.
-/

open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {grade : n → ℤ} {m : Fin k → ℤ} {x : E}
    {f : Input k → Forms E (Matrix n n ℝ) p}

section Shifts

variable {l : ℕ} {obj : n → Fin (l + 1)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)

include hf

theorem originalCutAtSplit_mem_shift (r q : ℕ) (h : r + q = p) (z : OriginalCutIndex p k) :
    originalCutAtSplit m f r q h z x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  subst p
  exact originalCutTerm_mem_shift r q hf z

theorem cutWordAtSplit_mem_shift (r q : ℕ) (h : r + q = p) (u : Cut k) :
    cutWordAtSplit m f r q h u x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  subst p
  exact cutTerm_mem_shift r q hf u

theorem cutAtSplit_mem_shift (r q : ℕ) (h : r + q = p) :
    cutAtSplit m f r q h x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  subst p
  exact cuts_mem_shift r q hf

theorem allCutTerm_mem_shift (z : Fin (p + 1) × OriginalCutIndex p k) :
    allCutTerm m f z x ∈ shift obj grade k (outputDegree m + 1 - p) :=
  originalCutAtSplit_mem_shift hf z.1.val (p - z.1.val) (by omega) z.2

theorem cutOriginalGroup_mem_shift (z : ExpansionIndex p k) :
    cutOriginalGroup m f z x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  unfold cutOriginalGroup
  exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun i _ =>
    allCutTerm_mem_shift hf (r, ⟨atCut z.1 i, z.2⟩)

theorem cutGroup_mem_shift (j : Counts k) :
    cutGroup m f j x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  rw [cutGroup_eq_sum]
  exact Submodule.sum_mem _ fun a _ => cutOriginalGroup_mem_shift hf ⟨j, a⟩

theorem allCuts_mem_shift :
    allCuts m f x ∈ shift obj grade k (outputDegree m + 1 - p) := by
  unfold allCuts
  exact Submodule.sum_mem _ fun r _ => cutAtSplit_mem_shift hf r.val (p - r.val) (by omega)

end Shifts

theorem allCuts_endpoints {obj : n → Fin (k + 1)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) i)
      (inputDegree m i) (f i) x)
    (r c : n) (h : allCuts m f x r c ≠ 0) :
    obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = outputDegree m + 1 - p :=
  endpoints (allCuts_mem_shift hf) r c h

end GlobalResolutions.Kernel.Bar
