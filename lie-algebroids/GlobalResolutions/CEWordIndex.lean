module

public import GlobalResolutions.CEWordProducts

@[expose] public section

/-!
# The same words as lists and indexed families
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

variable {G} {n : ℕ}

theorem wordValue_ofFn (w : Fin n → Σ i, G i) :
    wordValue A (List.ofFn w) = word A w := by
  rw [wordValue, List.map_ofFn]
  rfl

theorem word_get (w : List (Σ i, G i)) : word A w.get = wordValue A w := by
  rw [← wordValue_ofFn, List.ofFn_get]

omit [∀ i, AddCommGroup (G i)] in
theorem inputWeight_ofFn (w : Fin n → Σ i, G i) :
    inputWeight (List.ofFn w) = wordWt w := by
  rw [inputWeight, List.map_ofFn, Fin.sum_ofFn]
  rfl

omit [∀ i, AddCommGroup (G i)] in
theorem wordWt_get (w : List (Σ i, G i)) : wordWt w.get = inputWeight w := by
  rw [← inputWeight_ofFn, List.ofFn_get]

end GlobalResolutions.Kernel.CE
