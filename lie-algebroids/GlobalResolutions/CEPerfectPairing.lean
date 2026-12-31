module

public import GlobalResolutions.CEReconstruction
public import GlobalResolutions.CEExpansionCriterion
public import GlobalResolutions.CEWeightForms

@[expose] public section

/-!
# Perfectness in every weight

Both sides are finite projective in each weight. The cochain map
is evaluation on the separately multilinear quotient.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem input_piece_finite_projective (n : ℕ) :
    Module.Finite A (piece A G n) ∧ Module.Projective A (piece A G n) :=
  (input_expansion A G n).finite_projective

theorem cochain_piece_finite_projective (n : ℕ) :
    Module.Finite A (piece A (duals A G) n) ∧ Module.Projective A (piece A (duals A G) n) :=
  (cochain_expansion A G n).finite_projective

theorem pairing_bijective (n : ℕ) : Function.Bijective (onPieces (pairing A G) n) :=
  ⟨(cochain_expansion A G n).separates, (input_expansion A G n).surjective⟩

theorem flipped_pairing_bijective (n : ℕ) :
    Function.Bijective (onPieces (pairing A G).flip n) :=
  ⟨(input_expansion A G n).separates, (cochain_expansion A G n).surjective⟩

def gradedPair (n : ℕ) : piece A (duals A G) n ≃ₗ[A] (piece A G n →ₗ[A] A) :=
  LinearEquiv.ofBijective _ (pairing_bijective A G n)

theorem gradedPair_apply (n : ℕ) (f : piece A (duals A G) n) (c : piece A G n) :
    gradedPair A G n f c = pairing A G f.val c.val := rfl

/-- Every separately multilinear graded symmetric cochain of weight n
is represented by a unique split element of the same weight. -/
def cochainWords (n : ℕ) : piece A (duals A G) n ≃ₗ[A] weightForms A G A n :=
  (gradedPair A G n).trans (weightEquiv A G A n)

theorem cochainWords_apply (n : ℕ) (f : piece A (duals A G) n)
    (w : List (Σ i, G i)) :
    (cochainWords A G n f).val w = pairing A G f.val (wordValue A w) := by
  have h := onPieces_projectPiece (pairing A G).flip
    (fun hx hy hd => pairing_orthogonal A G hy hx (Ne.symm hd)) (wordValue A w) f
  exact h

theorem existsUnique_cochain (n : ℕ) (f : List (Σ i, G i) → A) (hf : WordLaw A G A f)
    (hw : ∀ w, inputWeight w ≠ n → f w = 0) :
    ∃! z : piece A (duals A G) n, ∀ w, pairing A G z.val (wordValue A w) = f w := by
  let b : weightForms A G A n := ⟨f, (mem_weightForms A G A).mpr ⟨hf, hw⟩⟩
  obtain ⟨z, hz⟩ := (cochainWords A G n).surjective b
  refine ⟨z, fun w => ?_, ?_⟩
  · rw [← cochainWords_apply, hz]
  · intro y hy
    apply (cochainWords A G n).injective
    rw [hz]
    apply Subtype.ext
    exact funext fun w => (cochainWords_apply A G n y w).trans (hy w)

/-- All mixed cochains of finite weight support, with no fixed amplitude. -/
def normalizedDual : Split A (duals A G) ≃ₗ[A] finiteDual A G :=
  finiteDualEquiv (pairing A G) (pairing_orthogonal A G) (pairing_bijective A G)

theorem normalizedDual_apply (f : Split A (duals A G)) (c : Split A G) :
    (normalizedDual A G f).val c = pairing A G f c := rfl

end GlobalResolutions.Kernel.CE
