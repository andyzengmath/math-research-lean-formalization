module

public import GlobalResolutions.BarInput
public import GlobalResolutions.BarDistribute

@[expose] public section

/-!
# Expansion at the changed slot

The individual parts of the differential or product are themselves
smooth. We apply the normal estimate with a fixed choice of original
operand degrees, then take their finite disjoint union. Linearity
identifies the limit with the sum for the unexpanded operation.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

namespace Operation

variable (o : Operation) {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- Keep the original operand degrees as well as every resulting form degree. -/
def component (u : Refined p k o.removed) (s : o.Parts p) (x : E) : A :=
  (-1 : ℝ) ^ o.sign m u.1.change •
    expanded (o.newDegrees m u.1.change) (o.pieceInputs m f u.1.change s) ⟨u.1.result, u.2⟩ x

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hf : ∀ i, SmoothForms P (f i))

include hf

theorem refined_eq_sum_parts (u : Refined p k o.removed) {x : E} (hx : x ∈ P) :
    o.refined m f u x = ∑ s, o.component m f u s x := by
  let c := u.1.change
  rw [refined, expanded_sum_input (o.newDegrees m c) u.1.result c.2 u.2
    (o.inputs m f c) (o.pieceInputs m f c) (o.smooth_pieceInputs m f hf c)
    (o.inputs_off m f c) (o.inputs_at m f c) (unique_input _ _) hx, Finset.smul_sum]
  rfl

variable [FiniteDimensional ℝ E] [CompleteSpace A] (hP : UniqueDiffOn ℝ P)

include hP

private theorem normal_fixed_parts (s : o.Parts p) :
    Normal P (fun u => o.component m f u s)
      (fun x => ∑ c : Change k o.removed, (-1 : ℝ) ^ o.sign m c •
        series (o.newDegrees m c) (o.pieceInputs m f c s) x) := by
  have h (c : Change k o.removed) :=
    (normal_expanded (o.newDegrees m c) _ (o.smooth_pieceInputs m f hf c s) hP).smul hP
      ((-1 : ℝ) ^ o.sign m c)
  exact (Normal.sigma (J := fun c : Change k o.removed => ExpansionIndex p c.arity)
    h hP).reindex (refinedEquiv p k o.removed) _ (fun _ => rfl)

/-- Normal convergence for arbitrary finite sets of changed words with
all their degree choices, before summing over the original operands. -/
theorem normal_components :
    Normal P (fun u : Σ _ : Refined p k o.removed, o.Parts p =>
      o.component m f u.1 u.2) (o.total m f) := by
  let e := ((Equiv.sigmaEquivProd (Refined p k o.removed) (o.Parts p)).trans
    (Equiv.prodComm _ _)).trans (Equiv.sigmaEquivProd _ _).symm
  have h := (Normal.sigma (J := fun _ : o.Parts p => Refined p k o.removed)
    (o.normal_fixed_parts m f hf hP) hP).reindex e
      (fun u => o.component m f u.1 u.2) (fun _ => rfl)
  have hr := (h.regroup hP).congr_terms (u := o.refined m f)
    (fun u _ hx => (o.refined_eq_sum_parts m f hf u hx).symm)
  exact h.congr_total fun _ hx =>
    (hr.hasSum hx).unique ((o.normal_refined m f hf hP).hasSum hx)

end Operation

end GlobalResolutions.Kernel.Bar
