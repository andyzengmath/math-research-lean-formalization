module

public import GlobalResolutions.BarSimplexForms
public import GlobalResolutions.BarIdentityForm
public import GlobalResolutions.BarFaceGrading

@[expose] public section

/-!
# Graded frames under arbitrary simplex operators

At a fixed parameter the object labels, total degrees and matrix
blocks are unchanged. A function may depend on the point of the
simplex. Constant identity matrices pull back to the same constants.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {p q k l : ℕ} {E A n : Type*} {x : E}

section Coefficients

variable [NormedRing A] [NormedAlgebra ℝ A]

theorem ZeroFormAt.pullSimplex {f : Forms E A p} (hf : ZeroFormAt f x)
    (σ : SimplexMap p q) : ZeroFormAt (σ.pull f) x := by
  intro b hb t ht
  ext v
  rw [SimplexMap.pull_apply, formComponent]
  split
  · rename_i h
    have hne : (⟨b.val, h⟩ : Fin (p + 1)) ≠ 0 :=
      fun he => hb (Fin.ext (congrArg (@Fin.val (p + 1)) he))
    rw [hf _ hne _ (σ.mapsTo_ordered ht)]
    rfl
  · rfl

theorem SimplexMap.pull_constantForm (σ : SimplexMap p q) (u : A) :
    σ.pull (constantForm E p u) = constantForm E q u := by
  funext b y
  cases b using Fin.cases with
  | zero =>
    change σ.pullForm (formComponent (constantForm E p u) 0) y = _
    rw [formComponent, dite_eq_left (Nat.succ_pos p)]
    ext v
    rfl
  | succ i =>
    rw [SimplexMap.pull, formComponent]
    split
    · rename_i h
      have hne : (⟨i.succ.val, h⟩ : Fin (p + 1)) ≠ 0 := by
        intro he
        exact Fin.succ_ne_zero i (Fin.ext (congrArg (@Fin.val (p + 1)) he))
      rw [constantForm_of_ne _ hne]
      rfl
    · rfl

theorem SimplexMap.pull_unaryConstant (σ : SimplexMap p q) (B : Forms E A p) (u : A) :
    (fun i => σ.pull (unaryConstant B u i)) = unaryConstant (σ.pull B) u := by
  funext i
  cases i with
  | inl _ => rfl
  | inr _ => exact σ.pull_constantForm u

end Coefficients

variable [Fintype n] {obj : n → Fin (l + 1)} {grade : n → ℤ}

theorem HasShift.pullSimplex {s m : ℤ} {f : Forms E (Matrix n n ℝ) p}
    (hf : HasShift obj grade s m f x) (σ : SimplexMap p q) :
    HasShift obj grade s m (σ.pull f) x := by
  intro b t ht v
  rw [SimplexMap.pull_apply, formComponent]
  split
  · exact hf _ _ (σ.mapsTo_ordered ht) _
  · exact Submodule.zero_mem _

theorem FramedAt.pullSimplex {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p}
    (hf : FramedAt obj grade path m f x) (σ : SimplexMap p q) :
    FramedAt obj grade path m (fun i => σ.pull (f i)) x := by
  intro i b t ht v r c hrc
  rw [SimplexMap.pull_apply, formComponent] at hrc
  split at hrc
  · exact hf i _ _ (σ.mapsTo_ordered ht) _ r c hrc
  · exact (hrc rfl).elim

end GlobalResolutions.Kernel.Bar
