module

public import GlobalResolutions.TwistSigns
public import GlobalResolutions.ZeroFormSlot

@[expose] public section

/-!
# Homogeneous components of a twisted word

In simplex dimension `d + 1`, expand every input over all its form degrees,
including degree zero. The shuffle integral itself removes the zero-form
slots and the degree profiles with the wrong number of arguments.
-/

open MeasureTheory
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open TimeShuffle

/-- Form components in every degree from zero to the dimension of the simplex. -/
abbrev Components (I E A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] (d : ℕ) :=
  ∀ _ : I, (a : Fin (d + 2)) → Raw.Coefficient E A d a.val

/-- Surplus degrees of the positive-form contributions to a nonempty word. -/
abbrev Profile (d N : ℕ) :=
  {r : Fin N → Fin (d + 1) // (∑ i, (r i).val) = d ∧ 0 < N}

variable {I E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d N : ℕ}
    (f : Components I E A d) (l : Fin N → I) (m : Fin N → ℤ) (χ : ℤ)

/-- The internal degree in slot i is the total degree `m i` minus the form degree. -/
def rawTerm (a : Fin N → Fin (d + 2)) (x : E) : A :=
  (-1 : ℝ) ^ χ •
    (-1 : ℝ) ^ (∑ i, ∑ j ∈ Finset.Ioi i, (m i - (a i).val) * (a j).val) •
      ∫ t, Raw.topValue (q := fun i => (a i).val) (fun i => f (l i) (a i))
        (∑ i, (a i).val) x t ∂measure N d

/-- The object series begins at length one. The identity edge is a separate term. -/
def fullWord (x : E) : A :=
  if 0 < N then ∑ a, rawTerm f l m χ a x else 0

/-- Component indexed by its surplus degree. -/
def positiveForm (a : I × Fin (d + 1)) : Coefficient E A d a.2.val :=
  f a.1 a.2.succ

/-- The same unsuspended expression on the positive form components. -/
def positiveTerm (r : Fin N → Fin (d + 1)) (x : E) : A :=
  (-1 : ℝ) ^ χ •
    (-1 : ℝ) ^ matrixSign (fun i => (r i).val)
      (fun i => m i - ((r i).val + 1 : ℕ)) •
        ∫ t, topValue (r := fun a : I × Fin (d + 1) => a.2.val)
          (positiveForm f) (fun i => (l i, r i)) (∑ i, ((r i).val + 1)) x t ∂measure N d

/-- A nonzero contribution needs a time argument at every slot and exactly
one argument for every time or cube direction. -/
theorem rawTerm_support (a : Fin N → Fin (d + 2)) (x : E)
    (h : rawTerm f l m χ a x ≠ 0) :
    (∀ i, a i ≠ 0) ∧ (∑ i, (a i).val) = N + d := by
  constructor
  · intro i hi
    have hv : (a i).val = 0 := congrArg Fin.val hi
    apply h
    rw [rawTerm, Raw.integral_topValue_zero (q := fun j => (a j).val) _ i hv, smul_zero,
      smul_zero]
  · by_contra hcard
    have : IsEmpty (Raw.Assignment (fun i => (a i).val) d) := by
      refine ⟨fun e => hcard ?_⟩
      simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_sum]
        using Fintype.card_congr e
    apply h
    simp [rawTerm, Raw.topValue]

/-- Evaluate a positive degree choice by the same shuffle, in the alphabet
used for the analytic estimate. -/
theorem rawTerm_succ (r : Fin N → Fin (d + 1)) (x : E) :
    rawTerm f l m χ (fun i => (r i).succ) x = positiveTerm f l m χ r x := by
  have hs : (∑ i, ∑ j ∈ Finset.Ioi i, (m i - (r i).succ.val) * (r j).succ.val) =
      matrixSign (fun i => (r i).val) (fun i => m i - ((r i).val + 1 : ℕ)) := by
    simp only [matrixSign, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  unfold rawTerm positiveTerm
  rw [hs]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  exact Raw.topValue_succ (r := fun a : I × Fin (d + 1) => a.2.val) (positiveForm f)
    (fun i => (l i, r i)) _ x t

/-- Include the admissible profiles into the full product of degree choices. -/
def Profile.degrees : Profile d N ↪ (Fin N → Fin (d + 2)) where
  toFun r i := (r.val i).succ
  inj' := by
    intro r s h
    exact Subtype.ext (funext fun i => Fin.succ_injective _ (congrFun h i))

theorem rawTerm_zero_off_profiles (hN : 0 < N) (a : Fin N → Fin (d + 2))
    (ha : a ∉ Set.range (Profile.degrees (d := d) (N := N))) (x : E) :
    rawTerm f l m χ a x = 0 := by
  by_contra h
  obtain ⟨hp, hsum⟩ := rawTerm_support f l m χ a x h
  let r : Fin N → Fin (d + 1) := fun i => (a i).pred (hp i)
  have he (i) : (r i).succ = a i := Fin.succ_pred _ _
  have hr : (∑ i, (r i).val) = d := by
    have htotal : (∑ i, (r i).succ.val) = N + d := by simp only [he, hsum]
    simp only [Fin.val_succ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at htotal
    omega
  exact ha ⟨⟨r, hr, hN⟩, funext he⟩

/-- The full homogeneous expansion reduces to all surplus profiles, each
exactly once, without any restriction on the initial degree choices. -/
theorem fullWord_eq (x : E) :
    fullWord f l m χ x = ∑ r : Profile d N, positiveTerm f l m χ r.val x := by
  by_cases hN : 0 < N
  · rw [fullWord, ite_eq_left hN]
    symm
    exact Fintype.sum_of_injective Profile.degrees Profile.degrees.injective _ _
      (fun a ha => rawTerm_zero_off_profiles f l m χ hN a ha x)
      (fun r => (rawTerm_succ f l m χ r.val x).symm)
  · have : IsEmpty (Profile d N) := ⟨fun r => hN r.property.2⟩
    rw [fullWord, ite_eq_right hN, Finset.sum_of_isEmpty]

end GlobalResolutions.Kernel.Twist
