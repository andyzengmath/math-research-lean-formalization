module

public import GlobalResolutions.CEPieceProjection
public import GlobalResolutions.CEWordQuotient

@[expose] public section

/-!
# The quotient in a single weight
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

variable (M : Type*) [AddCommGroup M] [Module A M]

/-- A cochain on words of weight d, extended by zero to the other weights. -/
def weightForms (d : ℤ) : Submodule A (List (Σ i, G i) → M) where
  carrier := {f | f ∈ wordForms A G M ∧ ∀ w, inputWeight w ≠ d → f w = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨add_mem hf.1 hg.1, fun w hw => ?_⟩
    rw [Pi.add_apply, hf.2 w hw, hg.2 w hw, zero_add]
  smul_mem' := by
    intro a f hf
    refine ⟨(wordForms A G M).smul_mem a hf.1, fun w hw => ?_⟩
    rw [Pi.smul_apply, hf.2 w hw, smul_zero]

theorem mem_weightForms {d : ℤ} {f : List (Σ i, G i) → M} :
    f ∈ weightForms A G M d ↔ WordLaw A G M f ∧
      ∀ w, inputWeight w ≠ d → f w = 0 := Iff.rfl

variable [Algebra ℝ A]

def readPiece (d : ℤ) : (piece A G d →ₗ[A] M) →ₗ[A] weightForms A G M d where
  toFun L := by
    refine ⟨_, (mem_weightForms A G M).mpr
      ⟨wordLaw_of_linear A G M (L.comp (projectPiece A G d)), ?_⟩⟩
    intro w hw
    rw [LinearMap.comp_apply, projectPiece_other A G (wordValue_homogeneous A w) hw, map_zero]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readPiece_apply (d : ℤ) (L : piece A G d →ₗ[A] M) (w : List (Σ i, G i)) :
    (readPiece A G M d L).val w = L (projectPiece A G d (wordValue A w)) := rfl

/-- Cochains on the homogeneous quotient are exactly graded symmetric,
separately A-multilinear functions supported at that weight. -/
def weightEquiv (d : ℤ) : (piece A G d →ₗ[A] M) ≃ₗ[A] weightForms A G M d :=
  LinearEquiv.ofBijective (readPiece A G M d) (by
    constructor
    · intro L K h
      have h' : L.comp (projectPiece A G d) = K.comp (projectPiece A G d) :=
        word_ext A G M fun w => congrFun (congrArg Subtype.val h) w
      apply LinearMap.ext
      intro x
      simpa only [LinearMap.comp_apply, projectPiece_self] using LinearMap.congr_fun h' x.val
    · intro f
      let g : wordForms A G M := ⟨f.val, f.property.1⟩
      refine ⟨(extendWords A G M g).comp (piece A G d).subtype, Subtype.ext ?_⟩
      funext w
      rw [readPiece_apply]
      by_cases h : inputWeight w = d
      · have hw := wordValue_homogeneous A w
        rw [h] at hw
        let x : piece A G d := ⟨wordValue A w, hw⟩
        rw [projectPiece_self A G x]
        exact extendWords_apply A G M g w
      · rw [projectPiece_other A G (wordValue_homogeneous A w) h, map_zero, f.property.2 w h])

theorem weightEquiv_apply (d : ℤ) (L : piece A G d →ₗ[A] M) (w : List (Σ i, G i)) :
    (weightEquiv A G M d L).val w = L (projectPiece A G d (wordValue A w)) := rfl

end GlobalResolutions.Kernel.CE
