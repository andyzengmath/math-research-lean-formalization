module

public import GlobalResolutions.BarSampleKernel
public import GlobalResolutions.TwistComponents

@[expose] public section

/-!
# Vanishing of the signed top coefficients

Each shuffle assigns the common kernel direction to an argument of one
factor. That factor vanishes before multiplication or summation.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.SimplexMap

variable {p d N : ℕ} {E A I : Type*} [NormedRing A] [NormedAlgebra ℝ A]

open TimeShuffle

variable (σ : SimplexMap p (d + 1)) (hσ : ¬ StrictMono σ)
include hσ

/-- The null set depends only on the simplex operator and the word length.
The original form degrees can even exceed the dimension of the source. -/
theorem blockProduct_pull_ae_zero (hN : 0 < N) :
    ∀ᵐ t ∂measure N d, ∀ (a : Fin N → ℕ) (g : ∀ i, Form E A p (a i))
      (e : Raw.Assignment a d) (x : E),
      Raw.blockProduct (q := a) (fun i => σ.pullForm (g i)) e x t = 0 := by
  filter_upwards [σ.ae_slot_kernel hσ hN] with t ht
  obtain ⟨b, hb⟩ := ht
  intro a g e x
  obtain ⟨⟨i, j⟩, he⟩ := e.surjective b
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨i, ?_⟩
  unfold Raw.block
  apply σ.pullForm_zero_of_kernel (g i) _ _ j
  rw [he]
  exact hb i

theorem topValue_pullForm_ae_zero (hN : 0 < N) {a : Fin N → ℕ}
    (g : ∀ i, Form E A p (a i)) (b : ℕ) (x : E) :
    ∀ᵐ t ∂measure N d, Raw.topValue (q := a) (fun i => σ.pullForm (g i)) b x t = 0 := by
  filter_upwards [σ.blockProduct_pull_ae_zero (E := E) (A := A) hσ hN] with t ht
  exact Finset.sum_eq_zero fun e _ => by rw [ht a g e x, smul_zero]

theorem integrable_topValue_pullForm (hN : 0 < N) {a : Fin N → ℕ}
    (g : ∀ i, Form E A p (a i)) (b : ℕ) (x : E) :
    Integrable (fun t => Raw.topValue (q := a) (fun i => σ.pullForm (g i)) b x t)
      (measure N d) :=
  (integrable_zero _ A _).congr
    ((σ.topValue_pullForm_ae_zero hσ hN g b x).mono fun _ ht => ht.symm)

theorem integral_topValue_pullForm (hN : 0 < N) {a : Fin N → ℕ}
    (g : ∀ i, Form E A p (a i)) (b : ℕ) (x : E) :
    (∫ t, Raw.topValue (q := a) (fun i => σ.pullForm (g i)) b x t ∂measure N d) = 0 :=
  integral_eq_zero_of_ae (σ.topValue_pullForm_ae_zero hσ hN g b x)

theorem topValue_pull_ae_zero (hN : 0 < N) (f : I → Forms E A p) (u : Fin N → I)
    (a : Fin N → Fin (d + 2)) (b : ℕ) (x : E) :
    ∀ᵐ t ∂measure N d, Raw.topValue (q := fun i => (a i).val)
      (fun i => σ.pull (f (u i)) (a i)) b x t = 0 :=
  σ.topValue_pullForm_ae_zero hσ hN (a := fun i => (a i).val)
    (fun i => formComponent (f (u i)) (a i).val) b x

theorem integrable_topValue_pull (hN : 0 < N) (f : I → Forms E A p) (u : Fin N → I)
    (a : Fin N → Fin (d + 2)) (b : ℕ) (x : E) :
    Integrable (fun t => Raw.topValue (q := fun i => (a i).val)
      (fun i => σ.pull (f (u i)) (a i)) b x t) (measure N d) :=
  (integrable_zero _ A _).congr
    ((σ.topValue_pull_ae_zero hσ hN f u a b x).mono fun _ ht => ht.symm)

/-- Both the insertion sign and the matrix sign multiply the zero integral. -/
theorem rawTerm_pull_zero (hN : 0 < N) (f : I → Forms E A p) (u : Fin N → I)
    (m : Fin N → ℤ) (χ : ℤ) (a : Fin N → Fin (d + 2)) (x : E) :
    rawTerm (fun i => σ.pull (f i)) u m χ a x = 0 := by
  rw [rawTerm, integral_eq_zero_of_ae (σ.topValue_pull_ae_zero hσ hN f u a _ x),
    smul_zero, smul_zero]

/-- At length zero the definition excludes the empty word from the integral. -/
theorem fullWord_pull_zero (f : I → Forms E A p) (u : Fin N → I)
    (m : Fin N → ℤ) (χ : ℤ) (x : E) :
    fullWord (fun i => σ.pull (f i)) u m χ x = 0 := by
  rw [fullWord]
  split
  · rename_i hN
    exact Finset.sum_eq_zero fun a _ => σ.rawTerm_pull_zero hσ hN f u m χ a x
  · rfl

end GlobalResolutions.Kernel.Bar.SimplexMap
