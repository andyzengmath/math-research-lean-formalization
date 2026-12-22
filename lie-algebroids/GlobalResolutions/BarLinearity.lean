module

public import GlobalResolutions.TwistIntegrable
public import GlobalResolutions.TwistTaylor
public import GlobalResolutions.TwistSmooth

@[expose] public section

/-!
# Finite sums in a single marked input

A morphism occurs once in its block word. Expand its coefficient at that
position, leaving every other factor in place. This works for each raw
form-degree choice, with the original matrix and insertion signs, before
discarding words with zero-form slots.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open Twist TimeShuffle

variable {B : Type*} [Fintype B] {N : ℕ}

/-- Distribute over one factor of a product in the given order. -/
private theorem prod_sum_slot {A : Type*} [Semiring A] (r : Fin N)
    (f : Fin N → A) (g : B → Fin N → A)
    (he : ∀ i, i ≠ r → ∀ b, g b i = f i) (hs : f r = ∑ b, g b r) :
    (List.ofFn f).prod = ∑ b, (List.ofFn (g b)).prod := by
  induction N with
  | zero => exact Fin.elim0 r
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    cases r using Fin.cases with
    | zero =>
      have htail (b : B) : (fun i : Fin N => g b i.succ) = fun i => f i.succ :=
        funext fun i => he _ i.succ_ne_zero b
      simp only [htail, hs, Finset.sum_mul]
    | succ r =>
      have htail := ih r (fun i => f i.succ) (fun b i => g b i.succ)
        (fun _ h => he _ ((Fin.succ_injective _).ne h)) hs
      simp only [he 0 r.succ_ne_zero.symm, htail, Finset.mul_sum]

variable {I E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d k : ℕ}

private theorem topValue_sum_input (l : Fin N → I) (i : I) (a : Fin N → Fin (d + 2))
    (f : Components I E A d) (g : B → Components I E A d)
    (he : ∀ j, j ≠ i → ∀ b, g b j = f j) (hs : f i = ∑ b, g b i)
    (hu : ∃! r, l r = i) (x : E) (t : Times N × Times d) :
    Raw.topValue (q := fun r => (a r).val) (fun r => f (l r) (a r)) (∑ r, (a r).val) x t =
      ∑ b, Raw.topValue (q := fun r => (a r).val) (fun r => g b (l r) (a r))
        (∑ r, (a r).val) x t := by
  classical
  obtain ⟨r, hr, huniq⟩ := hu
  unfold Raw.topValue
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.smul_sum]
  apply congrArg
  unfold Raw.blockProduct orderedProduct
  symm
  refine prod_sum_slot r _ _ ?_ ?_
  · intro j hj b
    simp only [Raw.block, he _ (fun h => hj (huniq j h)) b]
  · simp only [Raw.block, hr, hs, Finset.sum_apply, sum_apply]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

/-- Distribute inside the actual signed integral for any tuple of form degrees.
Integrability of the finitely many summands follows from the positive components. -/
theorem rawTerm_sum_input (l : Fin N → I) (m : Fin N → ℤ) (χ : ℤ)
    (i : I) (a : Fin N → Fin (d + 2)) (f : Components I E A d) (g : B → Components I E A d)
    (hg : ∀ b, SmoothPositive P (g b)) (he : ∀ j, j ≠ i → ∀ b, g b j = f j)
    (hs : f i = ∑ b, g b i) (hu : ∃! r, l r = i) (hx : x ∈ P) :
    rawTerm f l m χ a x = ∑ b, rawTerm (g b) l m χ a x := by
  have hint := integral_finsetSum Finset.univ (fun b _ => rawTerm_integrable (g b) (hg b) l a hx)
  simp only [rawTerm, topValue_sum_input l i a f g he hs hu, hint, Finset.smul_sum]

/-- A finite sum in a unique morphism slot, with every insertion count fixed. -/
theorem blockTerm_sum_input (m : Fin k → ℤ) (j : Fin (k + 1) → ℕ) (a : Fin k)
    (f : Components (Input k) E A d) (g : B → Components (Input k) E A d)
    (hg : ∀ b, SmoothPositive P (g b)) (he : ∀ i, i ≠ .inr a → ∀ b, g b i = f i)
    (hs : f (.inr a) = ∑ b, g b (.inr a))
    (hu : ∃! r, input j r = .inr a) (hx : x ∈ P) :
    blockTerm m f j x = ∑ b, blockTerm m (g b) j x := by
  have hn : 0 < (blocks j).length := hu.exists.choose.pos
  simp only [blockTerm, fullWord, ite_eq_left hn]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ =>
    (rawTerm_sum_input (input j) (slotDegree j m) (chi j m) (.inr a) u f g hg he hs hu hx).symm

end GlobalResolutions.Kernel.Bar
