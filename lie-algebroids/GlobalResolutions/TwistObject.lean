module

public import GlobalResolutions.TwistTaylor
public import GlobalResolutions.TwistEdge
public import GlobalResolutions.TwistUnit
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

/-!
# The object series and its edge unit

For a single object, one natural number specifies the entire word of
structure forms. The nonempty terms start at length one. The term at
length zero is the identity on every edge and vanishes in higher dimensions.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}
    (m : Fin 0 → ℤ) (f : Components (Input 0) E A d)

/-- The value of the object cochain in simplex degree `d + 1`. -/
def objectValue (x : E) : A :=
  (if d = 0 then 1 else 0) + ∑' n : ℕ, blockTerm m f (fun _ => n + 1) x

/-- Include the unit one-cochain as the zeroth term. -/
def objectTerm (n : ℕ) : E → A :=
  Nat.casesOn (motive := fun _ => E → A) n
    (fun _ => if d = 0 then 1 else 0) (fun l => blockTerm m f (fun _ => l + 1))

section Convergence

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- The series of all positive lengths inherits normal convergence from the
Taylor series indexed by the block length at the single object. -/
theorem normal_nonempty (h : Normal P (blockTerm m f) (taylor m f)) :
    Normal P (fun n : ℕ => blockTerm m f (fun _ => n + 1))
      (fun x => ∑' n : ℕ, blockTerm m f (fun _ => n + 1) x) := by
  let e := Equiv.funUnique (Fin 1) ℕ
  have hr := h.reindex e.symm (fun n => blockTerm m f (fun _ => n)) (by
    intro n
    apply congrArg (blockTerm m f)
    apply e.injective
    rw [Equiv.apply_symm_apply]
    rfl)
  have ht := hr.tail (by
    funext x
    rw [blockTerm, fullWord, ite_eq_right (by decide)]
    rfl)
  exact ht.congr_total ht.eqOn_tsum

/-- Adding the unit one-cochain preserves normal convergence with every
external derivative on the parameter set. -/
theorem normal_object (h : Normal P (blockTerm m f) (taylor m f)) (hP : UniqueDiffOn ℝ P) :
    Normal P (objectTerm m f) (objectValue m f) :=
  (normal_nonempty m f h).cons hP (fun _ => if d = 0 then 1 else 0) contDiffOn_const

end Convergence

variable [CompleteSpace A]

/-- For a constant connection the nonempty words and the separate identity
give precisely the Banach-algebra exponential. -/
theorem objectValue_edge_exp (f : Components (Input 0) E A 0) (x : E) (X : A)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, edgeFactor f x s = X) :
    objectValue m f x = NormedSpace.exp X := by
  simp only [objectValue, ↓reduceIte, NormedSpace.exp_eq_tsum ℝ]
  rw [(NormedSpace.expSeries_summable' (𝕂 := ℝ) X).tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  refine congrArg (fun a : A => 1 + a) (tsum_congr fun n => ?_)
  exact fullWord_edge_const f (fun _ => n + 1) m (Nat.succ_pos n) x X hX

theorem objectValue_edge_zero (f : Components (Input 0) E A 0) (x : E)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, edgeFactor f x s = 0) :
    objectValue m f x = 1 := by
  rw [objectValue_edge_exp m f x 0 hX, NormedSpace.exp_zero]

end GlobalResolutions.Kernel.Twist
