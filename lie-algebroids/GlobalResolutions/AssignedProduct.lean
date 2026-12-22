module

public import GlobalResolutions.FormSamples
public import GlobalResolutions.SlotDifferential
public import GlobalResolutions.TimeShuffles

@[expose] public section

/-!
# Top coefficients of the ordered product of pullbacks

A coordinate assigned to a different slot's time variable annihilates
the alternating map. In the surviving terms the first argument in each
factor is time. Its remaining arguments are precisely the assigned cube
directions, in their original order.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle

variable {I E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {r : I → ℕ} {N d : ℕ}

/-- The ordered basis has the N time vectors before the d cube vectors. -/
def direction : Fin N ⊕ Fin d → Times N × Times d
  | .inl i => (Pi.single i 1, 0)
  | .inr j => (0, Pi.single j 1)

variable (f : ∀ i, Coefficient E A d (r i)) (l : Fin N → I)

/-- The joint pullback in slot i on the vectors assigned by e. -/
def block (e : Assignment (r ∘ l) d) (i : Fin N) (x : E) (t : Times N × Times d) : A :=
  f (l i) (x, slotPath d i t)
    (fun j => fderiv ℝ (slotPath d i) t (direction (e ⟨i, j⟩)))

def blockProduct (e : Assignment (r ∘ l) d) (x : E) (t : Times N × Times d) : A :=
  orderedProduct (fun i y => block f l e i y t) x

variable {t : Times N × Times d}

/-- Every time vector in a nonzero product belongs to its own block. -/
theorem supports_of_ne_zero
    (ht : ∀ i j : Fin N, j ≠ i → fderiv ℝ (slotPath d i) t (Pi.single j 1, 0) = 0)
    (e : Assignment (r ∘ l) d) (x : E) (h : blockProduct f l e x t ≠ 0) :
    Supports e := by
  rintro ⟨i, k⟩ j hpos
  change i = j
  by_contra hij
  apply h
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨i, ?_⟩
  unfold block
  apply ContinuousAlternatingMap.map_coord_zero _ k
  rw [hpos]
  exact ht i j (Ne.symm hij)

variable (b : (Σ i, Fin (r (l i))) ≃ Fin d) (σ : Equiv.Perm (Fin d))

/-- The coefficient label keeps its actual letter and its ordered list of cube vectors. -/
def label (i : Fin N) : DirectionLabel d r := ⟨l i, fun j => σ (b ⟨i, j⟩)⟩

theorem block_attach
    (ht : ∀ i : Fin N, ∀ v : Times N × Times d, fderiv ℝ (slotPath d i) t v =
      fderiv ℝ theta (sampleTime d i t) (v.1 i, v.2))
    (i : Fin N) (x : E) :
    block f l (attach b σ) i x t =
      sampleCoefficient f (label l b σ i) (x, (pathSamples d).atSlot i t) := by
  apply congrArg (f (l i) (x, slotPath d i t))
  funext j
  cases j using Fin.cases with
  | zero =>
    change fderiv ℝ (slotPath d i) t (Pi.single i 1, 0) =
      fderiv ℝ theta (sampleTime d i t) (1, 0)
    simpa using ht i (Pi.single i 1, 0)
  | succ j => exact ht i (0, Pi.single (σ (b ⟨i, j⟩)) 1)

/-- Replacing the full time list by one time and the cube in each term
recovers the same ordered product. -/
theorem blockProduct_attach
    (ht : ∀ i : Fin N, ∀ v : Times N × Times d, fderiv ℝ (slotPath d i) t v =
      fderiv ℝ theta (sampleTime d i t) (v.1 i, v.2))
    (x : E) :
    blockProduct f l (attach b σ) x t =
      orderedProduct (fun i y =>
        sampleCoefficient f (label l b σ i) (y, (pathSamples d).atSlot i t)) x := by
  simp only [blockProduct, orderedProduct, block_attach f l b σ ht]

end GlobalResolutions.Kernel.TimeShuffle
