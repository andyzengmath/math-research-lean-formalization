module

public import GlobalResolutions.BarInputCochain
public import GlobalResolutions.BarChangeReading
public import GlobalResolutions.BarZeroFormFaces

@[expose] public section

/-!
# Adjacent compositions at a zero-form morphism

A composition away from the marked morphism leaves it in a word of
arity at least two. Thus only the two neighboring pairs can contribute,
with opposite signs when both exist.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain)

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ClosedSlot

open Change

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section

variable (m : Fin (k + 2) → ℤ) (f : Input (k + 2) → Forms E A p) (x : E)

/-- Compose at source rank a before applying the Taylor series, without the bar sign. -/
def pairSeries (a : Fin (k + 1)) : Cochain (Δ[p] : SSet.{0}) A :=
  let c := mapPair (k := k + 2) a
  faceSeries (c.degrees m (m a.succ + m a.castSucc))
    (c.replace f (product (m a.succ) (f (.inr a.succ)) (f (.inr a.castSucc)))) x

private theorem composition_eq_sum :
    compositionCochain m f x = ∑ a : Fin (k + 1), koszul (a.val : ℤ) • pairSeries m f x a := rfl

/-- An untouched zero-form survives at a different rank from the composite. -/
theorem pairSeries_zero (a : Fin (k + 1)) (i : Fin (k + 2))
    (h : ZeroFormAt (f (.inr i)) x) (hl : i ≠ a.castSucc) (hr : i ≠ a.succ) :
    pairSeries m f x a = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
  have hj : j ≠ a := by
    rintro rfl
    exact hl (Fin.succAbove_succ_of_le _ _ le_rfl)
  dsimp only [pairSeries]
  rw [mapPair_replace]
  refine faceSeries_zeroForm_higher (k := k + 1) _ j ?_ (by omega)
  rw [Sum.elim_inr, Function.update_of_ne hj]
  exact h

theorem composition_source (h : ZeroFormAt (f (.inr 0)) x) :
    compositionCochain m f x = pairSeries m f x 0 := by
  rw [composition_eq_sum, Fintype.sum_eq_single 0, Fin.val_zero, Nat.cast_zero,
    koszul_zero, one_smul]
  intro a ha
  exact smul_eq_zero_of_right _ (pairSeries_zero m f x a 0 h
    ((Fin.castSucc_injective _).ne ha).symm (Fin.succ_ne_zero a).symm)

theorem composition_target (h : ZeroFormAt (f (.inr (Fin.last (k + 1)))) x) :
    compositionCochain m f x = koszul (k : ℤ) • pairSeries m f x (Fin.last k) := by
  rw [composition_eq_sum, Fintype.sum_eq_single (Fin.last k), Fin.val_last]
  intro a ha
  exact smul_eq_zero_of_right _ (pairSeries_zero m f x a _ h
    (Fin.castSucc_ne_last a).symm ((Fin.succ_injective _).ne ha).symm)

end

theorem composition_interior (m : Fin (k + 3) → ℤ) (f : Input (k + 3) → Forms E A p) (x : E)
    (i : Fin (k + 1)) (h : ZeroFormAt (f (.inr i.succ.castSucc)) x) :
    compositionCochain m f x =
      koszul (i.val : ℤ) • (pairSeries m f x i.castSucc - pairSeries m f x i.succ) := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [composition_eq_sum, ← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ}) ?_,
    Finset.sum_pair hne]
  · rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, koszul_add_one, neg_smul,
      smul_sub, sub_eq_add_neg]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact smul_eq_zero_of_right _ (pairSeries_zero m f x a _ h
      ((Fin.castSucc_injective _).ne ha.2).symm ((Fin.succ_injective _).ne ha.1).symm)

end GlobalResolutions.Kernel.Bar.ClosedSlot
