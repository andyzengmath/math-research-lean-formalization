module

public import GlobalResolutions.CESuspendedWords

@[expose] public section

/-!
# Induction on suspended words

For homogeneous arguments, induction by appending a single letter
retains the weight of the prefix.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] {G : ℕ → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

@[elab_as_elim]
theorem Homogeneous.snoc_induction {P : ℤ → Split A G → Prop}
    {d : ℤ} {x : Split A G} (h : Homogeneous A G d x)
    (zero : ∀ e, P e 0)
    (one : P 0 1)
    (smul : ∀ a : A, ∀ {e z}, P e z → P e (a • z : Split A G))
    (add : ∀ {e z t}, P e z → P e t → P e (z + t))
    (snoc : ∀ {e z}, Homogeneous A G e z → P e z →
      ∀ i u, P (e + degree i) (z * symbol A G i u)) :
    P d x := by
  have aux : ∀ {k y}, Homogeneous A G k y → ∀ {e z}, Homogeneous A G e z →
      P e z → P (e + k) (z * y) := by
    intro k y hy
    induction hy with
    | zero =>
      intros
      rw [mul_zero]
      apply zero
    | coeff a =>
      intro e z _ hz
      rw [add_zero, ← Algebra.commutes, ← Algebra.smul_def]
      exact smul a hz
    | gen i u =>
      intro e z he hz
      exact snoc he hz i u
    | add _ _ hu hv =>
      intro e z he hz
      rw [mul_add]
      exact add (hu he hz) (hv he hz)
    | mul h₁ _ hu hv =>
      intro e z he hz
      rw [← mul_assoc, ← add_assoc]
      exact hv (he.mul h₁) (hu he hz)
  simpa only [zero_add, one_mul] using aux h homogeneous_one one

theorem Homogeneous.word_induction {P : ℤ → Split A G → Prop}
    {d : ℤ} {x : Split A G} (h : Homogeneous A G d x)
    (zero : ∀ e, P e 0)
    (word : ∀ w : List (Σ i, G i), P (inputWeight w) (wordValue A w))
    (smul : ∀ a : A, ∀ {e z}, P e z → P e (a • z))
    (add : ∀ {e z t}, P e z → P e t → P e (z + t)) :
    P d x := by
  have aux : ∀ w : List (Σ i, G i), P (d + inputWeight w) (x * wordValue A w) := by
    refine h.snoc_induction
      (P := fun e z => ∀ w : List (Σ i, G i),
        P (e + inputWeight w) (z * wordValue A w)) ?_ ?_ ?_ ?_ ?_
    · intro e w
      rw [zero_mul]
      apply zero
    · intro w
      rw [zero_add, one_mul]
      exact word w
    · intro a _ _ ih w
      rw [smul_mul_assoc]
      exact smul a (ih w)
    · intro _ _ _ ih jh w
      rw [add_mul]
      exact add (ih w) (jh w)
    · intro _ _ _ ih i u w
      rw [mul_assoc, add_assoc]
      simpa only [inputWeight, List.map_cons, List.sum_cons, wordValue_cons] using
        ih (⟨i, u⟩ :: w)
  simpa only [inputWeight, List.map_nil, List.sum_nil, add_zero, wordValue_nil, mul_one]
    using aux []

section

variable (A) (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

/-- Reduce a statement on all elements to prepending one letter at a time. -/
@[elab_as_elim]
theorem cons_induction {P : Split A E → Prop} (one : P 1)
    (smul : ∀ (a : A) x, P x → P (a • x))
    (gen_mul : ∀ j (x : E j) y, P y → P (symbol A E j x * y))
    (add : ∀ x y, P x → P y → P (x + y)) (z : Split A E) : P z := by
  suffices ∀ x y, P y → P (x * y) by
    simpa only [mul_one] using this z 1 one
  intro x
  induction x using induction A E with
  | coeff a =>
    intro y hy
    rw [← Algebra.smul_def]
    exact smul a y hy
  | gen j x => exact gen_mul j x
  | mul _ _ hx hy =>
    intro y h
    rw [mul_assoc]
    exact hx _ (hy y h)
  | add _ _ hx hy =>
    intro y h
    rw [add_mul]
    exact add _ _ (hx y h) (hy y h)

end

variable (A G)

theorem word_induction (P : Split A G → Prop)
    (words : ∀ w : List (Σ i, G i), P (wordValue A w))
    (smul : ∀ (a : A) {x}, P x → P (a • x))
    (add : ∀ {x y}, P x → P y → P (x + y))
    (x : Split A G) : P x := by
  have aux : ∀ w : List (Σ i, G i), P (wordValue A w * x) := by
    induction x using cons_induction A G with
    | one =>
      intro w
      rw [mul_one]
      exact words w
    | smul a _ ih =>
      intro w
      rw [mul_smul_comm]
      exact smul a (ih w)
    | gen_mul i u z ih =>
      intro w
      have h := ih (w ++ [⟨i, u⟩])
      rw [wordValue_append, wordValue_cons, wordValue_nil, mul_one, mul_assoc] at h
      exact h
    | add _ _ ih jh =>
      intro w
      rw [mul_add]
      exact add (ih w) (jh w)
  simpa only [wordValue_nil, one_mul] using aux []

end GlobalResolutions.Kernel.CE
