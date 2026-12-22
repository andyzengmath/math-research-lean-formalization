module

public import GlobalResolutions.BarOperation
public import GlobalResolutions.BarPlain
public import GlobalResolutions.BarExtension

@[expose] public section

/-!
# The signed differential and merger series

Use the suspended prefix of the original word and the actual local bar
sign. Regroup only after transferring the normal estimates from the
changed words. Every surviving degree assignment can be kept separate.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k b p : ℕ}

/-- Degrees of every letter in the word after the indicated operation. -/
abbrev ResultDegrees (p : ℕ) (z : Position k b) :=
  Fin (blocks z.result).length → Fin (p + 1)

abbrev Refined (p k b : ℕ) := Σ z : Position k b, ResultDegrees p z

def refinedEquiv (p k b : ℕ) :
    Refined p k b ≃ Σ c : Change k b, ExpansionIndex p c.arity :=
  (Equiv.sigmaCongrLeft (β := fun u : Σ c : Change k b, Counts c.arity =>
    Fin (blocks u.2).length → Fin (p + 1)) (changeEquiv k b)).trans
    (Equiv.sigmaAssoc (fun c : Change k b => fun j : Counts c.arity =>
      Fin (blocks j).length → Fin (p + 1)))

namespace Operation

variable (o : Operation) {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- The b₁ or b₂ term at an original position, with the outer bare
unsuspension and the suspended prefix sign. -/
def term (z : Position k o.removed) (x : E) : A :=
  (-1 : ℝ) ^ o.positionSign m z •
    suspendedWord (o.newDegrees m z.change) (o.inputs m f z.change) z.result x

/-- Signed sum over the finitely many resulting chains of objects. -/
def total (x : E) : A :=
  ∑ c : Change k o.removed, (-1 : ℝ) ^ o.sign m c •
    series (o.newDegrees m c) (o.inputs m f c) x

def group (j : Counts k) (x : E) : A :=
  ∑ i, o.term m f ⟨j, i⟩ x

/-- Crossing and insertion signs are already included in the new word. -/
theorem term_eq (z : Position k o.removed) (x : E) :
    o.term m f z x = (-1 : ℝ) ^ o.sign m z.change •
      word (o.newDegrees m z.change) (o.inputs m f z.change) z.result x := by
  rw [term, suspendedWord_eq, smul_smul, ← zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), o.sign_eq]

/-- Keep the form degrees of the resulting letters at every position. -/
def refined (u : Refined p k o.removed) (x : E) : A :=
  (-1 : ℝ) ^ o.sign m u.1.change •
    expanded (o.newDegrees m u.1.change) (o.inputs m f u.1.change) ⟨u.1.result, u.2⟩ x

theorem refined_eq_suspended (u : Refined p k o.removed) (x : E) :
    o.refined m f u x = (-1 : ℝ) ^ o.positionSign m u.1 •
      suspendedExpanded (o.newDegrees m u.1.change) (o.inputs m f u.1.change)
        ⟨u.1.result, u.2⟩ x := by
  rw [refined, suspendedExpanded_eq, smul_smul, ← zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), o.sign_eq]

theorem term_eq_sum (z : Position k o.removed) (x : E) :
    o.term m f z x = ∑ r, o.refined m f ⟨z,r⟩ x := by
  rw [o.term_eq, word_eq_sum, Finset.smul_sum]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)

include hf

theorem extends_total : Extends P (o.total m f) := by
  unfold total
  exact extends_sum _ _ fun c _ =>
    (extends_series _ _ (o.smooth_inputs m f hf c)).smul _

include hP

theorem normal_refined : Normal P (o.refined m f) (o.total m f) := by
  have h (c : Change k o.removed) :=
    (normal_expanded (o.newDegrees m c) _ (o.smooth_inputs m f hf c) hP).smul hP
      ((-1 : ℝ) ^ o.sign m c)
  exact (Normal.sigma (J := fun c : Change k o.removed => ExpansionIndex p c.arity)
    h hP).reindex (refinedEquiv p k o.removed) _ (fun _ => rfl)

/-- Normal convergence over the original tuples and every eligible slot,
including all adjacent pairs in the binary case. -/
theorem normal_terms : Normal P (o.term m f) (o.total m f) :=
  ((o.normal_refined m f hf hP).regroup hP).congr_terms
    (fun z x _ => (o.term_eq_sum m f z x).symm)

theorem normal_grouped : Normal P (o.group m f) (o.total m f) :=
  (o.normal_terms m f hf hP).regroup hP

end Operation

end GlobalResolutions.Kernel.Bar
