module

public import GlobalResolutions.CEWordBounds
public import GlobalResolutions.CEWordQuotient

@[expose] public section

/-!
# The decomposition of a weight by arity

The relations on suspended words preserve length. The length projections
therefore descend to the quotient and preserve weight. At weight n they
split the module into the arities 0 through n, including the empty word
in weight zero.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

theorem arity_wordLaw (k : ℕ) :
    WordLaw A G (Split A G) (fun w => if w.length = k then wordValue A w else 0) := by
  have h : WordLaw A G (Split A G) (wordValue A) :=
    wordLaw_of_linear A G _ LinearMap.id
  constructor
  · intro v w i x y
    simp only [List.length_append, List.length_cons]
    split
    · exact h.add v w i x y
    · rw [zero_add]
  · intro v w i a x
    simp only [List.length_append, List.length_cons]
    split
    · exact h.smul v w i a x
    · rw [smul_zero]
  · intro v w i j x y
    simp only [List.length_append, List.length_cons]
    split
    · exact h.swap v w i j x y
    · rw [zsmul_zero]

/-- Retain exactly the words of length k. -/
def arityProjection (k : ℕ) : Module.End A (Split A G) :=
  extendWords A G (Split A G) ⟨_, (mem_wordForms A G _).mpr (arity_wordLaw A G k)⟩

theorem arityProjection_word (k : ℕ) (w : List (Σ i, G i)) :
    arityProjection A G k (wordValue A w) = if w.length = k then wordValue A w else 0 := by
  rw [arityProjection, extendWords_apply]

theorem arityProjection_homogeneous (k : ℕ) {d : ℤ} {x : Split A G}
    (hx : Homogeneous A G d x) : Homogeneous A G d (arityProjection A G k x) := by
  refine hx.word_induction
    (P := fun e z => Homogeneous A G e (arityProjection A G k z)) ?_ ?_ ?_ ?_
  · intro e
    rw [map_zero]
    exact .zero e
  · intro w
    rw [arityProjection_word]
    split
    · exact wordValue_homogeneous A w
    · exact .zero _
  · intro a _ _ h
    rw [map_smul]
    exact h.smul a
  · intro _ _ _ h h'
    rw [map_add]
    exact h.add h'

theorem arityProjection_idempotent (k : ℕ) (x : Split A G) :
    arityProjection A G k (arityProjection A G k x) = arityProjection A G k x := by
  have h : (arityProjection A G k).comp (arityProjection A G k) = arityProjection A G k := by
    apply word_ext A G (Split A G)
    intro w
    rw [LinearMap.comp_apply, arityProjection_word]
    split
    · rw [arityProjection_word, ite_eq_left ‹w.length = k›]
    · rw [map_zero]
  exact LinearMap.congr_fun h x

theorem arityProjection_orthogonal {k l : ℕ} (h : k ≠ l) (x : Split A G) :
    arityProjection A G k (arityProjection A G l x) = 0 := by
  have hz : (arityProjection A G k).comp (arityProjection A G l) = 0 := by
    apply word_ext A G (Split A G)
    intro w
    rw [LinearMap.comp_apply, LinearMap.zero_apply, arityProjection_word]
    split
    · rw [arityProjection_word, ‹w.length = l›, ite_eq_right h.symm]
    · rw [map_zero]
  exact LinearMap.congr_fun hz x

/-- A weight bound gives a finite reconstruction formula on homogeneous elements. -/
theorem sum_arityProjection (n : ℕ) {d : ℤ} {x : Split A G}
    (hx : Homogeneous A G d x) (hd : d ≤ n) :
    (∑ k : Fin (n + 1), arityProjection A G k.val x) = x := by
  refine hx.word_induction (P := fun e z => e ≤ n →
    (∑ k : Fin (n + 1), arityProjection A G k.val z) = z) ?_ ?_ ?_ ?_ hd
  · intro _ _
    simp only [map_zero, Finset.sum_const_zero]
  · intro w hw
    have hb : w.length < n + 1 := by
      have := inputWeight_ge_length w
      omega
    rw [Finset.sum_eq_single_of_mem (⟨w.length, hb⟩ : Fin (n + 1)) (Finset.mem_univ _)]
    · rw [arityProjection_word, ite_eq_left rfl]
    · intro k _ hk
      rw [arityProjection_word, ite_eq_right (fun he => hk (Fin.ext he.symm))]
  · intro a _ _ h he
    simp only [map_smul, ← Finset.smul_sum, h he]
  · intro _ _ _ h h' he
    simp only [map_add, Finset.sum_add_distrib, h he, h' he]

end GlobalResolutions.Kernel.CE
