module

public import GlobalResolutions.BarAlgebraInputForms
public import GlobalResolutions.BarMatrixCoeffBlock
public import GlobalResolutions.BarSmoothSlice
public import GlobalResolutions.ClosedSlotProduct

@[expose] public section

/-!
# Closedness of a change of frame

Differentiating within the closed simplex keeps a matrix in its block.
Thus the target projector acts as the identity on both terms of the
gauge formula after multiplication by the change of frame.
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p l : ℕ} {n E : Type*} [Fintype n] {obj : n → Fin (l + 1)}
    {a b : Fin (l + 1)} {A A' g : Forms E (Matrix n n ℝ) p} {x : E}

/-- The composite with the quotient map vanishes on the whole simplex. -/
private theorem derivative_mem_block {f : Times p → Matrix n n ℝ} {t : Times p}
    (ht : t ∈ ordered p) (hf : DifferentiableWithinAt ℝ f (ordered p) t)
    (hb : ∀ s ∈ ordered p, f s ∈ matrixBlock obj a b) (v : Times p) :
    fderivWithin ℝ f (ordered p) t v ∈ matrixBlock obj a b := by
  let B := matrixBlock obj a b
  have : IsClosed (B : Set (Matrix n n ℝ)) := Submodule.isClosed_of_finiteDimensional _
  have he : Set.EqOn (B.mkQL ∘ f) 0 (ordered p) :=
    fun s hs => (Submodule.Quotient.mk_eq_zero B).mpr (hb s hs)
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change (B.mkQL.comp (fderivWithin ℝ f (ordered p) t)) v = 0
  rw [← B.mkQL.fderivWithin_comp_left hf (uniqueDiffOn_ordered p t ht),
    fderivWithin_congr' he ht, fderivWithin_zero]
  rfl

variable [DecidableEq n]

/-- All components of the relative differential retain the block of the function. -/
theorem differential_mem_block (hg : SmoothSliceAt g x) (hz : ZeroFormAt g x)
    (hb : ∀ t ∈ ordered p, g 0 (x, t) ![] ∈ matrixBlock obj a b) :
    ∀ d t, t ∈ ordered p → ∀ v, differential g d (x, t) v ∈ matrixBlock obj a b := by
  have hm (d : Fin (p + 1)) (s : Times p) (hs : s ∈ ordered p) (v : Fin d.val → Times p) :
      g d (x, s) v ∈ matrixBlock obj a b := by
    by_cases hd : d = 0
    · subst d
      rw [Subsingleton.elim (α := Fin 0 → Times p) v ![]]
      exact hb s hs
    · rw [hz d hd s hs]
      exact Submodule.zero_mem _
  intro d t ht v
  cases d using Fin.cases with
  | zero =>
    rw [differential_zero]
    exact Submodule.zero_mem _
  | succ i =>
    have hd : DifferentiableWithinAt ℝ (fun s => g i.castSucc (x, s)) (ordered p) t :=
      ((hg.freeze i.castSucc).contDiffWithinAt (Set.mem_univ (0 : ℝ)) ht).differentiableWithinAt
        (by simp)
    rw [differential_succ, exteriorDerivative,
      extDerivWithin_apply hd (uniqueDiffOn_ordered p t ht)]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ ?_
    exact derivative_mem_block ht (hd.continuousAlternatingMap_apply_const _)
      (fun s hs => hm i.castSucc s hs _) _

/-- The gauge formula and the target-side inverse identity imply Hom-closedness. -/
theorem gauge_closed {u : Times p → Matrix n n ℝ}
    (hg : SmoothSliceAt g x) (hz : ZeroFormAt g x)
    (hb : ∀ t ∈ ordered p, g 0 (x, t) ![] ∈ matrixBlock obj a b)
    (hA : ∀ d t, t ∈ ordered p → ∀ v, A d (x, t) v ∈ matrixBlock obj a a)
    (hi : ∀ t ∈ ordered p, g 0 (x, t) ![] * u t = projector obj a)
    (he : ∀ d t, t ∈ ordered p → ∀ v, A' d (x, t) v =
      u t * A d (x, t) v * g 0 (x, t) ![] + u t * differential g d (x, t) v) :
    ∀ d t, t ∈ ordered p → homDifferential 0 A g A' d (x, t) = 0 := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  change homDifferential 0 A g A' d (x, t) v = 0
  rw [homDifferential, zpow_zero, Pi.sub_apply, Pi.sub_apply, sub_apply,
    Pi.add_apply, Pi.add_apply, add_apply, Pi.smul_apply, Pi.smul_apply, smul_apply, one_smul,
    hz.product_right 1 A d ht v, hz.product_left A' d ht v, he d t ht v, mul_add]
  simp only [← mul_assoc, hi t ht, projector_mul_of_mem_matrixBlock (hA d t ht v),
    projector_mul_of_mem_matrixBlock (differential_mem_block hg hz hb d t ht v)]
  rw [add_comm, sub_self]

end GlobalResolutions.Kernel.Bar.FrameChange
