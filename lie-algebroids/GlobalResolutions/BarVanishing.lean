module

public import GlobalResolutions.BarSeries

@[expose] public section

/-!
# Vanishing and degree support of homogeneous words

A zero coefficient kills a chosen expansion even at a vertex. In
positive dimension the integral also vanishes if any slot is a zero-form,
regardless of its value, or if the sum of form degrees is wrong.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open TimeShuffle

variable {p k N : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem topValue_zero_of_coefficient {d : ℕ} {a : Fin N → ℕ} (g : ∀ i, Raw.Coefficient E A d (a i))
    (i : Fin N) (h : g i = 0) (b : ℕ) (x : E) (t : Times N × Times d) :
    Raw.topValue g b x t = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  have hv : Raw.blockProduct g e x t = 0 := by
    apply List.prod_eq_zero
    refine List.mem_ofFn.mpr ⟨i, ?_⟩
    simp only [Raw.block, h, Pi.zero_apply, zero_apply]
  rw [hv, smul_zero]

variable (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (z : ExpansionIndex p k)

theorem expanded_zero_of_coefficient (i : Fin (blocks z.1).length)
    (h : f (input z.1 i) (z.2 i) = 0) : expanded m f z = 0 := by
  funext x
  rcases z with ⟨j, a⟩
  cases p with
  | zero =>
    rw [expanded_zero, word_zero, vertexTerm]
    split
    · rename_i hj
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst i
      have ha : a = 0 := funext fun i => Fin.eq_zero (a i)
      subst a
      simp only [Pi.zero_apply] at h
      simp only [h, Pi.zero_apply, zero_apply, smul_zero]
    · rfl
  | succ d =>
    have ht := topValue_zero_of_coefficient (a := fun s => (a s).val)
      (fun s => f (input j s) (a s)) i h (∑ s, (a s).val) x
    simp only [expanded_succ, contribution, rawTerm, ht, integral_zero, smul_zero, ite_self,
      Pi.zero_apply]

/-- The unary vertex convention satisfies the same degree equality. -/
theorem expanded_support {x : E} (h : expanded m f z x ≠ 0) :
    (∑ i, (z.2 i).val) + 1 = (blocks z.1).length + p ∧
      (p = 0 → (blocks z.1).length = 1) ∧ (0 < p → ∀ i, z.2 i ≠ 0) := by
  rcases z with ⟨j, a⟩
  cases p with
  | zero =>
    rw [expanded_zero, word_zero, vertexTerm] at h
    split at h
    · rename_i hj
      simp [hj, Fin.eq_zero]
    · contradiction
  | succ d =>
    rw [expanded_succ, contribution] at h
    split at h
    · have ha := rawTerm_support _ _ _ _ _ _ h
      exact ⟨congrArg Nat.succ ha.2, by simp, fun _ => ha.1⟩
    · contradiction

end GlobalResolutions.Kernel.Bar
