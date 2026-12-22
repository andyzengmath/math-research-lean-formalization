module

public import GlobalResolutions.KernelTop

@[expose] public section

/-!
# Vanishing of a word with a zero-form slot

In simplex dimension `p = d + 1`, each time direction must occur in the
top coefficient. A degree-zero factor has no argument for its own time.
The assignment sends that direction to another factor, whose pullback
annihilates it almost everywhere.
-/

open MeasureTheory
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d : ℕ} {q : Fin N → ℕ}

/-- Assign every argument of a word of arbitrary form degrees to a basis vector. -/
abbrev Assignment (q : Fin N → ℕ) (d : ℕ) :=
  (Σ i, Fin (q i)) ≃ Fin N ⊕ Fin d

abbrev Coefficient (E A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] (d k : ℕ) :=
  E × Times (d + 1) → Times (d + 1) [⋀^Fin k]→L[ℝ] A

def Increasing (e : Assignment q d) : Prop :=
  ∀ i, StrictMono (fun j : Fin (q i) => finSumFinEquiv (e ⟨i, j⟩))

/-- Count inversions in the full lexicographic order of the arguments. -/
def inversions (e : Assignment q d) : ℕ :=
  let X := Σ i, Fin (q i)
  (Finset.univ.filter fun p : X × X =>
    Sigma.Lex (· < ·) (fun _ => (· < ·)) p.1 p.2 ∧
      finSumFinEquiv (e p.2) < finSumFinEquiv (e p.1)).card

def shuffleWeight (b : ℕ) (e : Assignment q d) : ℝ :=
  if Increasing e then (-1 : ℝ) ^ (b + inversions e) else 0

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : ∀ i, Coefficient E A d (q i))

def block (e : Assignment q d) (i : Fin N) (x : E) (t : Times N × Times d) : A :=
  f i (x, slotPath d i t) (fun j => fderiv ℝ (slotPath d i) t (direction (e ⟨i, j⟩)))

def blockProduct (e : Assignment q d) (x : E) (t : Times N × Times d) : A :=
  orderedProduct (fun i y => block f e i y t) x

/-- Signed top coefficient, with the time coordinates before the cube coordinates. -/
def topValue (b : ℕ) (x : E) (t : Times N × Times d) : A :=
  ∑ e : Assignment q d, shuffleWeight b e • blockProduct f e x t

/-- The same exceptional set works for all assignments and all parameters. -/
theorem blockProduct_ae_zero (i : Fin N) (hi : q i = 0) :
    ∀ᵐ t ∂measure N d, ∀ (e : Assignment q d) (x : E), blockProduct f e x t = 0 := by
  filter_upwards [ae_slotPath_time N d] with t ht
  intro e x
  obtain ⟨⟨j, k⟩, he⟩ := e.surjective (Sum.inl i)
  have hij : i ≠ j := fun h => k.pos.ne' ((congrArg q h).symm.trans hi)
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨j, ?_⟩
  unfold block
  apply ContinuousAlternatingMap.map_coord_zero _ k
  rw [he]
  exact (ht j).2 i hij

theorem weighted_sum_ae_zero (i : Fin N) (hi : q i = 0) :
    ∀ᵐ t ∂measure N d, ∀ (x : E) (w : Assignment q d → ℝ),
      (∑ e, w e • blockProduct f e x t) = 0 := by
  filter_upwards [blockProduct_ae_zero f i hi] with t ht
  intro x w
  exact Finset.sum_eq_zero fun e _ => by rw [ht e x, smul_zero]

theorem integral_weighted_sum_zero (i : Fin N) (hi : q i = 0)
    (w : Times N × Times d → Assignment q d → ℝ) (x : E) :
    (∫ t, ∑ e, w t e • blockProduct f e x t ∂measure N d) = 0 :=
  integral_eq_zero_of_ae ((weighted_sum_ae_zero f i hi).mono fun t ht => ht x (w t))

theorem topValue_ae_zero (i : Fin N) (hi : q i = 0) (b : ℕ) :
    ∀ᵐ t ∂measure N d, ∀ x, topValue f b x t = 0 :=
  (weighted_sum_ae_zero f i hi).mono fun _ ht x => ht x (shuffleWeight b)

theorem integral_topValue_zero (i : Fin N) (hi : q i = 0) (b : ℕ) (x : E) :
    (∫ t, topValue f b x t ∂measure N d) = 0 :=
  integral_weighted_sum_zero f i hi (fun _ => shuffleWeight b) x

variable {I : Type*} {r : I → ℕ} (g : ∀ j, Kernel.Coefficient E A d (r j)) (l : Fin N → I)

/-- With positive degrees this is the ordered product used for the estimates. -/
theorem blockProduct_succ (e : TimeShuffle.Assignment (r ∘ l) d) (x : E)
    (t : Times N × Times d) :
    blockProduct (q := fun i => r (l i) + 1) (fun i => g (l i)) e x t =
      TimeShuffle.blockProduct g l e x t := rfl

/-- The signed coefficients also agree, including the full shuffle sign. -/
theorem topValue_succ (b : ℕ) (x : E) (t : Times N × Times d) :
    topValue (q := fun i => r (l i) + 1) (fun i => g (l i)) b x t =
      TimeShuffle.topValue g l b x t := by
  unfold topValue TimeShuffle.topValue
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : TimeShuffle.Increasing (r := r ∘ l) e
  · have he : Increasing e := h
    have hinv : inversions e = TimeShuffle.inversions (r := r ∘ l) e :=
      (TimeShuffle.inversions_eq_lex h).symm
    rw [shuffleWeight, ite_eq_left he, ite_eq_left h, hinv, blockProduct_succ]
  · have he : ¬ Increasing e := h
    rw [shuffleWeight, ite_eq_right he, ite_eq_right h, zero_smul]

end GlobalResolutions.Kernel.TimeShuffle.Raw
