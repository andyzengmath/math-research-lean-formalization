module

public import GlobalResolutions.CESuspendedWords

@[expose] public section

/-!
# Cochains on the suspended algebra before a weight is fixed

Multilinearity and adjacent signed interchange are conditions on
functions of actual words. The empty word has an unrestricted value
in the target module.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

variable (M : Type*) [AddCommGroup M] [Module A M]

structure WordLaw (f : List (Σ i, G i) → M) : Prop where
  add : ∀ (v w : List (Σ i, G i)) i (x y : G i),
    f (v ++ ⟨i, x + y⟩ :: w) = f (v ++ ⟨i, x⟩ :: w) + f (v ++ ⟨i, y⟩ :: w)
  smul : ∀ (v w : List (Σ i, G i)) i (a : A) (x : G i),
    f (v ++ ⟨i, a • x⟩ :: w) = a • f (v ++ ⟨i, x⟩ :: w)
  swap : ∀ (v w : List (Σ i, G i)) i j (x : G i) (y : G j),
    f (v ++ ⟨i, x⟩ :: ⟨j, y⟩ :: w) =
      koszul (degree i * degree j) • f (v ++ ⟨j, y⟩ :: ⟨i, x⟩ :: w)

def wordForms : Submodule A (List (Σ i, G i) → M) where
  carrier := {f | WordLaw A G M f}
  zero_mem' := by
    constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    change WordLaw A G M f at hf
    change WordLaw A G M g at hg
    constructor
    · intro v w i x y
      simp only [Pi.add_apply, hf.add, hg.add]
      exact add_add_add_comm _ _ _ _
    · intro v w i a x
      simp only [Pi.add_apply, hf.smul, hg.smul, smul_add]
    · intro v w i j x y
      simp only [Pi.add_apply, hf.swap v w i j x y, hg.swap v w i j x y, zsmul_add]
  smul_mem' := by
    intro a f hf
    change WordLaw A G M f at hf
    constructor
    · intro v w i x y
      simp only [Pi.smul_apply, hf.add, smul_add]
    · intro v w i b x
      simp only [Pi.smul_apply, hf.smul]
      exact smul_comm a b _
    · intro v w i j x y
      simp only [Pi.smul_apply, hf.swap v w i j x y]
      exact smul_comm a _ _

theorem mem_wordForms {f : List (Σ i, G i) → M} :
    f ∈ wordForms A G M ↔ WordLaw A G M f := Iff.rfl

theorem wordLaw_of_linear (L : Split A G →ₗ[A] M) :
    WordLaw A G M (fun w => L (wordValue A w)) := by
  constructor
  · intro v w i x y
    simp only [wordValue_append, wordValue_cons, map_add, add_mul, mul_add]
  · intro v w i a x
    simp only [wordValue_append, wordValue_cons, map_smul, smul_mul_assoc, mul_smul_comm]
  · intro v w i j x y
    simp only [wordValue_append, wordValue_cons]
    rw [← mul_assoc (symbol A G i x), symbol_mul, smul_mul_assoc, mul_smul_comm,
      map_zsmul, mul_assoc (symbol A G j y)]

end GlobalResolutions.Kernel.CE
