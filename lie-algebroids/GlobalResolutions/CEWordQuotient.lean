module

public import GlobalResolutions.CEInputAction
public import GlobalResolutions.CEWordInduction

@[expose] public section

/-!
# The multilinear graded symmetric quotient

Maps to any coefficient module are exactly the functions on all
suspended words that are linear in each slot and graded symmetric.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

variable (M : Type*) [AddCommGroup M] [Module A M]

theorem word_ext {L K : Split A G →ₗ[A] M}
    (h : ∀ w : List (Σ i, G i), L (wordValue A w) = K (wordValue A w)) : L = K := by
  apply LinearMap.ext
  refine word_induction A G (fun x => L x = K x) h ?_ ?_
  · intro a x hx
    rw [map_smul, map_smul, hx]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

/-- Precomposition with the quotient map on pure words. -/
def readWords : (Split A G →ₗ[A] M) →ₗ[A] wordForms A G M where
  toFun L := ⟨_, wordLaw_of_linear A G M L⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluate the representation on multilinear forms at the empty word. -/
def extendWords (f : wordForms A G M) : Split A G →ₗ[A] M :=
  ((LinearMap.proj []).comp (wordForms A G M).subtype).comp
    ((wordAction A G M).toLinearMap.flip f)

theorem extendWords_apply (f : wordForms A G M) (w : List (Σ i, G i)) :
    extendWords A G M f (wordValue A w) = f.val w :=
  wordAction_apply A G M w f []

def wordEquiv : (Split A G →ₗ[A] M) ≃ₗ[A] wordForms A G M :=
  LinearEquiv.ofBijective (readWords A G M) (by
    constructor
    · intro L K h
      exact word_ext A G M fun w => congrFun (congrArg Subtype.val h) w
    · exact fun f => ⟨extendWords A G M f, Subtype.ext (funext (extendWords_apply A G M f))⟩)

theorem wordEquiv_apply (L : Split A G →ₗ[A] M) (w : List (Σ i, G i)) :
    (wordEquiv A G M L).val w = L (wordValue A w) := rfl

end GlobalResolutions.Kernel.CE
