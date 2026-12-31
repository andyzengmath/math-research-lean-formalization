module

public import GlobalResolutions.MarkedBlockBounds
public import GlobalResolutions.IgusaWeightedTime

@[expose] public section

/-!
# Boundary formula for each assignment of a differentiated function

The only argument of the marked one-form must receive its own time.
If it does, integration replaces that factor by a value of the
original zero-form at each of the two neighboring times.
-/

open MeasureTheory Set
open scoped Classical
open GlobalResolutions.Kernel.OrderedSlice GlobalResolutions.Kernel.Bar.IgusaTime

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n d : ℕ} {q : Fin (n + 1) → ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : ∀ j, Coefficient E A d (q j)) (i : Fin (n + 1))

def markedTrace (g : Bar.Form E A (d + 1) 0) (e : Assignment q d) (x : E)
    (a : Times n → ℝ) : Times n × Times d → A :=
  if TakesOwnTime e i then trace a (beforeMark f e i x) (afterMark f e i x) g x else 0

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {g : Bar.Form E A (d + 1) 0}

/-- Smoothness of the other slots gives integrable products of the two norms. -/
theorem integrable_sides (e : Assignment q d)
    (hf : ∀ j : Fin n, Bar.SmoothForm P (f (i.succAbove j))) (hx : x ∈ P) :
    AEStronglyMeasurable (beforeMark f e i x) (measure n d) ∧
    AEStronglyMeasurable (afterMark f e i x) (measure n d) ∧
    Integrable (fun w => ‖beforeMark f e i x w‖ * ‖afterMark f e i x w‖) (measure n d) := by
  obtain ⟨hl, hr, C, hC, hb⟩ := marked_bounds f e i hf hx
  have hc : Integrable (fun _ => C * C) (measure n d) := integrableOn_const (finite_volume _ _).ne
  refine ⟨hl, hr, hc.mono' (hl.norm.mul hr.norm) (hb.mono ?_)⟩
  intro w hw
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hw.1 hw.2 (norm_nonneg _) hC

variable (hg : Bar.SmoothForm P g) (hf : ∀ j : Fin n, Bar.SmoothForm P (f (i.succAbove j)))
    (hx : x ∈ P)

include hg hf hx

theorem integrable_markedTrace (e : Assignment q d) {a : Times n → ℝ}
    (ha : Continuous a) (hm : MapsTo a (cube n) (Icc 0 1)) :
    Integrable (markedTrace f i g e x a) (measure n d) := by
  rw [markedTrace]
  split
  · obtain ⟨hl, hr, hi⟩ := integrable_sides f i e hf hx
    exact integrable_trace hg hx hl hr hi ha hm
  · exact integrable_zero _ _ _

variable (hi : q i = 1)
    (hslot : ∀ x z v, f i (x, z) (fun _ => v) = Bar.exteriorDerivative g (x, z) (fun _ => v))

include hi hslot

theorem integrable_blockProduct_marked (e : Assignment q d) :
    Integrable (blockProduct f e x) (measure (n + 1) d) := by
  by_cases he : TakesOwnTime e i
  · obtain ⟨hl, hr, hp⟩ := integrable_sides f i e hf hx
    refine (integrable_weightedRate hg hx hl hr hp i).congr ?_
    filter_upwards [blockProduct_marked_ae f i g hi hslot] with w hw
    exact ((hw e x).trans (ite_eq_left he)).symm
  · exact (integrable_zero _ _ _).congr
      ((blockProduct_foreign_ae f i).mono fun _ h => (h e he x).symm)

theorem integral_blockProduct_marked [CompleteSpace A] (e : Assignment q d) :
    (∫ w, blockProduct f e x w ∂measure (n + 1) d) =
      (∫ w, markedTrace f i g e x (upper i) w ∂measure n d) -
        ∫ w, markedTrace f i g e x (lower i) w ∂measure n d := by
  by_cases he : TakesOwnTime e i
  · obtain ⟨hl, hr, hp⟩ := integrable_sides f i e hf hx
    simp only [markedTrace, ite_eq_left he]
    rw [← integral_weightedRate hg hx hl hr hp i]
    refine integral_congr_ae ((blockProduct_marked_ae f i g hi hslot).mono fun w hw => ?_)
    exact (hw e x).trans (ite_eq_left he)
  · rw [integral_eq_zero_of_ae ((blockProduct_foreign_ae f i).mono fun _ h => h e he x)]
    simp [markedTrace, he]

end GlobalResolutions.Kernel.TimeShuffle.Raw
