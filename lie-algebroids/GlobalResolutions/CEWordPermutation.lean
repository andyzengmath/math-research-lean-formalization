module

public import GlobalResolutions.CEPermutation
public import GlobalResolutions.CEWordIndex
public import GlobalResolutions.CEWordQuotient

@[expose] public section

/-!
# Arbitrary Koszul permutations on suspended inputs
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

variable {n : ℕ}

theorem word_perm (w : Fin n → Σ i, G i) (σ : Equiv.Perm (Fin n)) :
    word A (w ∘ σ) = koszul (inversionWeight (fun j => degree (w j).1) σ) • word A w :=
  prod_ofFn_perm A G (fun j => wordSymbol A (w j)) (fun j => degree (w j).1)
    (fun j => Homogeneous.gen (w j).1 (w j).2) σ

variable (M : Type*) [AddCommGroup M] [Module A M]

theorem WordLaw.perm {f : List (Σ i, G i) → M} (h : WordLaw A G M f)
    (w : Fin n → Σ i, G i) (σ : Equiv.Perm (Fin n)) :
    f (List.ofFn (w ∘ σ)) =
      koszul (inversionWeight (fun j => degree (w j).1) σ) • f (List.ofFn w) := by
  let F : wordForms A G M := ⟨f, h⟩
  change F.val _ = _ • F.val _
  rw [← extendWords_apply, ← extendWords_apply, wordValue_ofFn, wordValue_ofFn,
    word_perm, map_zsmul]

end GlobalResolutions.Kernel.CE
