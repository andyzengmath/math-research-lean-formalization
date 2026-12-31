module

public import GlobalResolutions.FunctionWall
public import GlobalResolutions.MarkedInversions

@[expose] public section

/-!
# The marked traces in the shorter word

The retained slots use the same sampled jets after renumbering the
time axes. Compare the two products on the shorter domain and move
the common deletion sign outside both trace integrals.
-/

open MeasureTheory
open GlobalResolutions.Kernel.TimeShuffle
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem sampleTime_liftAxis (i : Fin (n + 1)) (j : Fin n) (u : Fin n ⊕ Fin d) :
    sampleTime d (i.succAbove j) (direction (Raw.liftAxis i u)) =
      sampleTime d j (direction u) := by
  cases u <;> simp [sampleTime, direction, Raw.liftAxis, Pi.single_apply]

section Deletion

variable {q : Fin (n + 1) → ℕ} (f : ∀ j, Raw.Coefficient E A d (q j))
    (i : Fin (n + 1)) (hi : q i = 1)

/-- The same argument of a retained form sees the same time and height vector. -/
theorem sampledBlock_delete (e : {e : Raw.Assignment q d // Raw.TakesOwnTime e i})
    (k : Fin n) (x : E) (u : ℝ × Times d) :
    Raw.sampledBlock f e.val (i.succAbove k) x u =
      Raw.sampledBlock (q := q ∘ i.succAbove) (fun j => f (i.succAbove j))
        (Raw.markedEquiv d i hi e) k x u := by
  apply congrArg (f (i.succAbove k) (x, theta u))
  funext a
  rw [Raw.markedEquiv_apply i hi e k a, sampleTime_liftAxis]

/-- All retained slots and assignments share one exceptional set on the shorter domain. -/
theorem remainingBlocks_delete_ae :
    ∀ᵐ w ∂measure n d, ∀ (e : {e : Raw.Assignment q d // Raw.TakesOwnTime e i}) (x : E),
      Raw.remainingBlocks f e.val i x w = List.ofFn (fun k =>
        Raw.block (q := q ∘ i.succAbove) (fun j => f (i.succAbove j))
          (Raw.markedEquiv d i hi e) k x w) := by
  filter_upwards [Raw.block_eq_sampled_ae (q := q ∘ i.succAbove)
    (fun j => f (i.succAbove j))] with w hw
  intro e x
  unfold Raw.remainingBlocks
  apply congrArg List.ofFn
  funext k
  rw [hw, sampledBlock_delete f i hi e]

include hi in
theorem signedTrace_short_ae (g : Form E A (d + 1) 0) (p : ℕ) (x : E) :
    ∀ᵐ w ∂measure n d, Raw.signedTrace f i g 0 x (neighbor p) w =
      (-1 : ℝ) ^ (i.val + ∑ k ∈ Finset.Iio i, q k) •
        shortTrace (q := q ∘ i.succAbove) (fun j => f (i.succAbove j)) i.val p g x w := by
  filter_upwards [remainingBlocks_delete_ae f i hi] with w hw
  have hz : (∑ e : {e : Raw.Assignment q d // ¬ Raw.TakesOwnTime e i},
      Raw.shuffleWeight 0 e.val • Raw.markedTrace f i g e.val x (neighbor p) w) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Raw.markedTrace, ite_eq_right e.property, Pi.zero_apply, smul_zero]
  rw [Raw.signedTrace, shortTrace, Finset.smul_sum,
    ← Fintype.sum_subtype_add_sum_subtype (fun e : Raw.Assignment q d => Raw.TakesOwnTime e i),
    hz, add_zero]
  refine Fintype.sum_equiv (Raw.markedEquiv d i hi) _ _ fun e => ?_
  rw [Raw.marked_weight i hi e, mul_smul, Raw.markedTrace, ite_eq_left e.property,
    IgusaTime.trace, Raw.beforeMark, Raw.afterMark, hw e x]
  rfl

end Deletion

/-- Integrating the differential of the function at the mark gives two
traces of the shorter word with the same orientation correction. -/
theorem rawFin_marked [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E} (v : Fin (n + 1) → Letter E A d) (i : Fin (n + 1))
    (g : Forms E A (d + 1)) (hg : SmoothForms P g)
    (hv : ∀ j, SmoothForms P (v (i.succAbove j)).2.2) (hx : x ∈ P)
    (ha : (v i).2.1 = 1) (he : (v i).2.2 = differentialPiece g 0) :
    rawFin v x = (-1 : ℝ) ^ (i.val + ∑ k ∈ Finset.Iio i, (v k).2.1.val) •
      (traceFin (v ∘ i.succAbove) i.val i.val (g 0) x -
        traceFin (v ∘ i.succAbove) i.val (i.val + 1) (g 0) x) := by
  let q (j : Fin (n + 1)) := (v j).2.1.val
  let f (j : Fin (n + 1)) : Raw.Coefficient E A d (q j) := (v j).2.2 (v j).2.1
  have hi : q i = 1 := by simp only [q, ha, Fin.val_one]
  have hslot (y : E) (z u : Times (d + 1)) :
      f i (y, z) (fun _ => u) = exteriorDerivative (g 0) (y, z) (fun _ => u) := by
    unfold f
    rw [he]
    exact differentialPiece_apply g 0 (v i).2.1 hi.symm _ _
  have hb (p : ℕ) :
      (∫ w, Raw.signedTrace f i (g 0) 0 x (neighbor p) w ∂measure n d) =
        (-1 : ℝ) ^ (i.val + ∑ k ∈ Finset.Iio i, q k) •
          traceFin (v ∘ i.succAbove) i.val p (g 0) x := by
    unfold traceFin
    rw [← integral_smul]
    exact integral_congr_ae (signedTrace_short_ae f i hi (g 0) p x)
  have hu : neighbor i.val = OrderedSlice.upper i := funext (neighbor_upper i)
  have hl : neighbor (i.val + 1) = OrderedSlice.lower i := funext (neighbor_lower i)
  change (∫ w, Raw.topValue f 0 x w ∂measure (n + 1) d) = _
  rw [Raw.integral_topValue_marked f i (hg 0) (fun j => hv j _) hx hi hslot 0,
    ← hu, ← hl, hb, hb, smul_sub]

end GlobalResolutions.Kernel.Bar.FunctionWord
