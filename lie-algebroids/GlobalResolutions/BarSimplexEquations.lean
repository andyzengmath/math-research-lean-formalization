module

public import GlobalResolutions.BarDegenerateInput
public import GlobalResolutions.BarDegenerateOutput
public import GlobalResolutions.BarSimplexInput
public import GlobalResolutions.BarSimplexTarget
public import GlobalResolutions.BarCochainEquation

@[expose] public section

/-!
# The finite identity along all simplex operators

An injective simplex uses the corresponding face hypothesis. On every
noninjective simplex the two finite expressions vanish separately.
Consequently the remaining face hypotheses are stable under arbitrary
simplex operators.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p q k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem SimplexMap.hasSum_outputWord_pull_zero (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E) :
    HasSum (fun z => outputWord m (fun i => σ.pull (f i)) z x) 0 := by
  simp_rw [σ.outputWord_pull_zero hσ m f]
  exact hasSum_zero

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {m : Fin k → ℤ} {f : Input k → Forms E A p}

theorem SimplexMap.word_identity_of_repeat (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (hf : ∀ i, SmoothForms P (f i))
    (hx : x ∈ P) (z : ExpansionIndex q k) :
    outputWord m (fun i => σ.pull (f i)) z x = inputWord m (fun i => σ.pull (f i)) z x :=
  (σ.outputWord_pull_zero hσ m f z x).trans (σ.inputWord_pull_zero hσ m f hf hx z).symm

theorem FaceWordIdentities.onSimplex (hw : FaceWordIdentities m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) (σ : SimplexMap p q)
    (hq : 0 < q) (z : ExpansionIndex q k) :
    outputWord m (fun i => σ.pull (f i)) z x = inputWord m (fun i => σ.pull (f i)) z x := by
  by_cases hσ : StrictMono σ
  · let e : Face p q := ⟨OrderEmbedding.ofStrictMono σ hσ⟩
    have he : e.simplex = σ := SSet.stdSimplex.ext _ _ (fun _ => rfl)
    rw [← he]
    simp only [SimplexMap.pull_face]
    by_cases hz : Contributing z
    · exact hw e hq z hz
    · exact (not_ne_iff.mp (mt (outputWord_support m _ z hq) hz)).trans
        (not_ne_iff.mp (mt (inputWord_support m _ z hq) hz)).symm
  · exact σ.word_identity_of_repeat hσ m f hf hx z

theorem FaceWordIdentities.pullSimplex (hw : FaceWordIdentities m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) (σ : SimplexMap p q) :
    FaceWordIdentities m (fun i => σ.pull (f i)) x := by
  intro r e hr z _
  simpa only [SimplexMap.pull_comp, SimplexMap.pull_face] using
    hw.onSimplex hf hx (σ.comp e.simplex) hr z

/-- Equality of the actual restricted sums under the remaining finite face hypotheses. -/
theorem FaceWordIdentities.equation [FiniteDimensional ℝ E] [CompleteSpace A]
    (hw : FaceWordIdentities m f x) (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)
    (hx : x ∈ P) (hflat : FlatAt f x) (σ : SimplexMap p q) :
    outputSum m (fun i => σ.pull (f i)) x =
      homTerms m (fun i => σ.pull (f i)) x + compositionTerms m (fun i => σ.pull (f i)) x := by
  rw [← σ.targetCochain_val, cochain_equation m f hf hP hx hflat hw, Raw.Cochain.add_val,
    σ.homCochain_val m f (fun a => hf (.inr a)) hx, σ.compositionCochain_val]

end GlobalResolutions.Kernel.Bar
