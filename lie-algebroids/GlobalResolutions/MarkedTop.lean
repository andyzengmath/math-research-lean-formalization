module

public import GlobalResolutions.MarkedTrace
public import GlobalResolutions.BarDifferentialPieces
public import GlobalResolutions.TwistComponents

@[expose] public section

/-!
# The signed homogeneous term with a differentiated zero-form

The original shuffle sign is applied to both traces. The matrix
crossings and insertion sign act on their difference as in the
unsuspended coefficient formula.
-/

open MeasureTheory Set
open scoped Classical
open GlobalResolutions.Kernel.OrderedSlice

noncomputable section

namespace GlobalResolutions.Kernel

variable {n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

namespace TimeShuffle.Raw

variable {q : Fin (n + 1) → ℕ} (f : ∀ j, Coefficient E A d (q j)) (i : Fin (n + 1))

def signedTrace (g : Bar.Form E A (d + 1) 0) (b : ℕ) (x : E)
    (a : Times n → ℝ) (w : Times n × Times d) : A :=
  ∑ e : Assignment q d, shuffleWeight b e • markedTrace f i g e x a w

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {g : Bar.Form E A (d + 1) 0} (hg : Bar.SmoothForm P g)
    (hf : ∀ j : Fin n, Bar.SmoothForm P (f (i.succAbove j))) (hx : x ∈ P)

include hg hf hx

theorem integrable_signedTrace (b : ℕ) {a : Times n → ℝ}
    (ha : Continuous a) (hm : MapsTo a (cube n) (Icc 0 1)) :
    Integrable (signedTrace f i g b x a) (measure n d) := by
  unfold signedTrace
  exact integrable_finsetSum _ fun e _ =>
    (integrable_markedTrace f i hg hf hx e ha hm).smul (shuffleWeight b e)

variable (hi : q i = 1)
    (hslot : ∀ x z v, f i (x, z) (fun _ => v) = Bar.exteriorDerivative g (x, z) (fun _ => v))

include hi hslot

theorem integrable_topValue_marked (b : ℕ) :
    Integrable (topValue f b x) (measure (n + 1) d) := by
  unfold topValue
  exact integrable_finsetSum _ fun e _ =>
    (integrable_blockProduct_marked f i hg hf hx hi hslot e).smul (shuffleWeight b e)

theorem integral_topValue_marked [CompleteSpace A] (b : ℕ) :
    (∫ w, topValue f b x w ∂measure (n + 1) d) =
      (∫ w, signedTrace f i g b x (upper i) w ∂measure n d) -
        ∫ w, signedTrace f i g b x (lower i) w ∂measure n d := by
  unfold topValue signedTrace
  have ht {a : Times n → ℝ} (ha : Continuous a) (hm : MapsTo a (cube n) (Icc 0 1)) :=
    integral_finsetSum Finset.univ (μ := measure n d)
      (f := fun e w => shuffleWeight b e • markedTrace f i g e x a w)
      (fun e _ => (integrable_markedTrace f i hg hf hx e ha hm).smul (shuffleWeight b e))
  rw [integral_finsetSum Finset.univ (μ := measure (n + 1) d)
        (f := fun e w => shuffleWeight b e • blockProduct f e x w)
        (fun e _ => (integrable_blockProduct_marked f i hg hf hx hi hslot e).smul
          (shuffleWeight b e)),
    ht (continuous_upper i) (fun _ => upper_mem i),
    ht (continuous_lower i) (fun _ => lower_mem i), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_smul, integral_smul, integral_smul,
    integral_blockProduct_marked f i hg hf hx hi hslot, smul_sub]

end TimeShuffle.Raw

namespace Twist

open TimeShuffle

variable {I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E}

/-- In the actual homogeneous expansion the marked component is the
degree-one output of the differential of the degree-zero input. -/
theorem rawTerm_differentialPiece (f : Components I E A d) (l : Fin (n + 1) → I)
    (m : Fin (n + 1) → ℤ) (χ : ℤ) (a : Fin (n + 1) → Fin (d + 2))
    (i : Fin (n + 1)) {g : Bar.Forms E A (d + 1)}
    (hg : Bar.SmoothForm P (g 0))
    (hf : ∀ j : Fin n, Bar.SmoothForm P (f (l (i.succAbove j)) (a (i.succAbove j))))
    (hx : x ∈ P) (hi : (a i).val = 1) (he : f (l i) = Bar.differentialPiece g 0) :
    let T := Raw.signedTrace (q := fun j => (a j).val) (fun j => f (l j) (a j))
      i (g 0) (∑ j, (a j).val) x
    rawTerm f l m χ a x = (-1 : ℝ) ^ χ •
      (-1 : ℝ) ^ (∑ j, ∑ k ∈ Finset.Ioi j, (m j - (a j).val) * (a k).val) •
        ((∫ w, T (upper i) w ∂measure n d) - ∫ w, T (lower i) w ∂measure n d) := by
  have hslot (u : E) (z v : Times (d + 1)) :
      f (l i) (a i) (u, z) (fun _ => v) =
        Bar.exteriorDerivative (g 0) (u, z) (fun _ => v) := by
    rw [he]
    exact Bar.differentialPiece_apply g 0 (a i) hi.symm _ _
  unfold rawTerm
  rw [Raw.integral_topValue_marked (q := fun j => (a j).val)
    (fun j => f (l j) (a j)) i hg hf hx hi hslot]

end Twist

end GlobalResolutions.Kernel
