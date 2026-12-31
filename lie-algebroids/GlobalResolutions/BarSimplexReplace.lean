module

public import GlobalResolutions.BarSimplexSeries
public import GlobalResolutions.BarSimplexDifferential
public import GlobalResolutions.BarInputCochain

@[expose] public section

/-!
# Substitution on a degenerate simplex

Pullback commutes with the differential on the closed simplex. That
is enough for every original summand, even when the ambient extensions
of the two forms differ.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p q d k N b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

open TimeShuffle

/-- Only values on the simplex over the selected parameter enter a raw integral. -/
theorem rawTerm_congr_on {I : Type*} {f g : I → Forms E A (d + 1)}
    (h : ∀ i a t, t ∈ ordered (d + 1) → f i a (x, t) = g i a (x, t))
    (l : Fin N → I) (m : Fin N → ℤ) (χ : ℤ) (a : Fin N → Fin (d + 2)) :
    rawTerm f l m χ a x = rawTerm g l m χ a x := by
  unfold rawTerm
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i : Fin N => ae_sampleTime_mem d i] with w hw
  have he (i : Fin N) : f (l i) (a i) (x, slotPath d i w) = g (l i) (a i) (x, slotPath d i w) :=
    h _ _ _ (theta_mem_ordered (hw i).1 (hw i).2)
  simp only [Raw.topValue, Raw.blockProduct, orderedProduct, Raw.block, he]

theorem expanded_congr_on (m : Fin k → ℤ) {f g : Input k → Forms E A q}
    (h : ∀ i a t, t ∈ ordered q → f i a (x, t) = g i a (x, t)) (z : ExpansionIndex q k) :
    expanded m f z x = expanded m g z x := by
  cases q with
  | zero =>
    have h0 : (0 : Times 0) ∈ ordered 0 := ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
    simp only [expanded_zero, word_zero, vertexTerm, h _ _ _ h0]
  | succ d =>
    rw [expanded_succ, expanded_succ, contribution, contribution]
    split
    · exact rawTerm_congr_on h _ _ _ _
    · rfl

namespace SimplexMap

variable (σ : SimplexMap p q) (f : Input k → Forms E A p)

theorem pull_replace_on (c : Change k b) {g : Forms E A p} {u : Forms E A q}
    (he : ∀ a t, t ∈ ordered q → σ.pull g a (x, t) = u a (x, t)) :
    ∀ i a t, t ∈ ordered q →
      σ.pull (c.replace f g i) a (x, t) = c.replace (fun i => σ.pull (f i)) u i a (x, t) := by
  intro i a t ht
  unfold Change.replace Pattern.replace
  cases origin c.1.total c.2 i with
  | none => exact he a t ht
  | some => rfl

theorem series_pull_replace (c : Change k b) (m : Fin c.arity → ℤ)
    {g : Forms E A p} {u : Forms E A q}
    (he : ∀ a t, t ∈ ordered q → σ.pull g a (x, t) = u a (x, t)) :
    series m (fun i => σ.pull (c.replace f g i)) x =
      series m (c.replace (fun i => σ.pull (f i)) u) x :=
  series_congr m (σ.pull_replace_on f c he)

theorem expanded_replace_zero (hσ : ¬ StrictMono σ) (c : Change k b)
    (m : Fin c.arity → ℤ) {g : Forms E A p} {u : Forms E A q}
    (he : ∀ a t, t ∈ ordered q → σ.pull g a (x, t) = u a (x, t))
    (z : ExpansionIndex q c.arity) :
    expanded m (c.replace (fun i => σ.pull (f i)) u) z x = 0 := by
  rw [← expanded_congr_on m (σ.pull_replace_on f c he)]
  cases q with
  | zero => exact Fin.elim0 (σ.exists_collapsed hσ).choose
  | succ d => exact σ.expanded_pull_zero hσ m _ z x

end SimplexMap

end GlobalResolutions.Kernel.Bar
