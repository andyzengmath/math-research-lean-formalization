module

public import GlobalResolutions.CutOuterFaces
public import GlobalResolutions.CutTrace
public import GlobalResolutions.CutEmpty

@[expose] public section

/-!
# The signed products at the extreme cuts

The empty side contributes the unit. The other side carries the
entire word, pulled back along the corresponding omitted-vertex face.
-/

open MeasureTheory GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem initial_of_eq {N m r b : ℕ} (hn : 0 + r = N) (hm : 0 + b = m)
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) :
    Cut.productOfEq hn hm f 0 x =
      ∫ w, topValue (q := q ∘ (Fin.cast hn ∘ Fin.natAdd 0))
        (fun i => (castTarget (congrArg (· + 2) hm) (backFace 0 b)).pullForm
          (f ((Fin.cast hn ∘ Fin.natAdd 0) i))) 0 x w ∂measure r b := by
  subst N m
  rw [Cut.productOfEq_rfl, Cut.empty_front, pow_zero, one_smul]
  rfl

private theorem final_of_eq {N m r b : ℕ} (hn : N + r = N) (hm : m + b = m)
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) :
    Cut.productOfEq hn hm f 0 x =
      ∫ w, topValue (fun i => (Bar.Face.omitVertex (Fin.last (m + 2))).pullForm (f i))
        0 x w ∂measure N m := by
  obtain rfl := Nat.add_eq_left.mp hn
  obtain rfl := Nat.add_eq_left.mp hm
  rw [Cut.productOfEq_rfl, Cut.empty_back]
  unfold Cut.frontForms
  rw [frontFace_omit_last]
  rfl

variable {n m : ℕ} {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

/-- At the initial cut, the back word omits the first vertex. -/
theorem signed_initial_product :
    (-1 : ℝ) ^ wordExponent q • upperProduct f 0 x 0 0 =
      wordIntegral (fun i => (Bar.Face.omitVertex 0).pullForm (f i)) x := by
  have hi : Fin.cast (Nat.zero_add (n + 1)) ∘ Fin.natAdd 0 = id := by
    funext i
    simp
  change (-1 : ℝ) ^ wordExponent q •
      Cut.productOfEq (Nat.zero_add (n + 1)) (Nat.zero_add m) f 0 x = _
  rw [initial_of_eq, backFace_omit_first, hi]
  rfl

/-- At the final cut, the front word omits the last vertex. -/
theorem signed_final_product :
    (-1 : ℝ) ^ wordExponent q • upperProduct f 0 x (Fin.last m) (Fin.last (n + 1)) =
      wordIntegral (fun i => (Bar.Face.omitVertex (Fin.last (m + 2))).pullForm (f i)) x := by
  rw [upperProduct, final_of_eq]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
