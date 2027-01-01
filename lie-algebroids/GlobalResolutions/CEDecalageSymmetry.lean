module

public import GlobalResolutions.CEDecalageValues

@[expose] public section

/-!
# Graded antisymmetry and suspended symmetry

The signs of the décalage change a family of operations which is graded antisymmetric for the
degrees of the modules `G i` to a family which is graded symmetric for the degrees of the
suspension. For two homogeneous neighbours of the degrees `i` and `j` the signs contribute the
factor `(-1) ^ (i + j)` (`apply_decalageInputs_swap`), and
`-(-1) ^ (i j) = (-1) ^ (i + j) (-1) ^ ((i + 1) (j + 1))` (`neg_koszul_mul`). The values of the
operations can lie in any abelian group. So the same lemmas are used for the brackets of an
`L∞`-algebroid and for the Taylor maps of an `∞`-morphism.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-- The sign of the exchange of two elements of the degrees `i` and `j` after the suspension. -/
theorem koszul_degree_mul (i j : ℕ) :
    koszul (degree i * degree j) = koszul ((i : ℤ) + j) * -koszul ((i : ℤ) * j) := by
  rw [← koszul_add_one, ← koszul_add, degree, degree]
  congr 1
  ring

/-- The sign of the exchange of two elements in a graded antisymmetric operation, in terms of the
degrees of the suspension. -/
theorem neg_koszul_mul (i j : ℕ) :
    -koszul ((i : ℤ) * j) = koszul ((i : ℤ) + j) * koszul (degree i * degree j) := by
  rw [koszul_degree_mul, ← mul_assoc, koszul_sq, one_mul]

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

section Inputs

variable {M : Type*} [AddCommGroup M] {F : List (⨁ i, G i) → M}

/-- The sign of the décalage in front of two homogeneous inputs. -/
theorem apply_decalageInputs_pair
    (hF : ∀ (v w : List (⨁ i, G i)) (a : ℤ) (x : ⨁ i, G i),
      F (v ++ (a • x) :: w) = a • F (v ++ x :: w))
    (v w : List (⨁ i, G i)) (i j : ℕ) (x : G i) (y : G j) :
    F (decalageInputs G 0 (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w)) =
      koszul (((w.length : ℤ) + 1) * i + w.length * (j : ℤ)) •
        F (decalageInputs G (w.length + 2) v ++ DirectSum.of G i x ::
          DirectSum.of G j y :: decalageInputs G 0 w) := by
  have hy := hF (decalageInputs G (w.length + 2) v ++ [DirectSum.of G i x])
    (decalageInputs G 0 w) (koszul (w.length * (j : ℤ))) (DirectSum.of G j y)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hy
  simp only [decalageInputs_append, decalageInputs, List.length_cons, Nat.add_zero,
    Nat.cast_succ, slotSign_of, hF]
  rw [koszul_add, mul_smul]
  exact congrArg (fun z => koszul (((w.length : ℤ) + 1) * i) • z) hy

/-- The signs of the décalage change a symmetry with the factor `c` for two neighbours of the
degrees `i` and `j` to a symmetry with the factor `(-1) ^ (i + j) c`. -/
theorem apply_decalageInputs_swap
    (hF : ∀ (v w : List (⨁ i, G i)) (a : ℤ) (x : ⨁ i, G i),
      F (v ++ (a • x) :: w) = a • F (v ++ x :: w))
    (i j : ℕ) (x : G i) (y : G j) (c : ℤ)
    (hc : ∀ v w, F (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w) =
      c • F (v ++ DirectSum.of G j y :: DirectSum.of G i x :: w))
    (v w : List (⨁ i, G i)) :
    F (decalageInputs G 0 (v ++ DirectSum.of G i x :: DirectSum.of G j y :: w)) =
      (koszul ((i : ℤ) + j) * c) •
        F (decalageInputs G 0 (v ++ DirectSum.of G j y :: DirectSum.of G i x :: w)) := by
  rw [apply_decalageInputs_pair hF, apply_decalageInputs_pair hF, hc, ← mul_smul, ← mul_smul]
  congr 1
  rw [mul_right_comm _ c, ← koszul_add]
  have he (r : ℤ) : (i : ℤ) + j + ((r + 1) * j + r * i) =
      (r + 1) * i + r * j + (j + (j : ℤ)) := by ring
  rw [he, koszul_add _ ((j : ℤ) + j), koszul_add (j : ℤ), koszul_sq, mul_one]

end Inputs

variable {l : List (⨁ i, G i) → ⨁ i, G i}

/-- With the signs of the décalage the operations are graded symmetric for the degrees of the
suspension. -/
theorem BracketLaw.suspend (h : BracketLaw G l) :
    MixedWordLaw ℝ G (⨁ i, G i) (applyDecalage G l) := by
  have hm := h.toMultilinearLaw.applyDecalage
  refine ⟨hm.add, hm.smul, ?_⟩
  intro v w i j x y
  rw [koszul_degree_mul]
  exact apply_decalageInputs_swap h.zsmul i j x y _ (fun u z => h.swap u z i j x y) v w

/-- Operations which are graded symmetric for the degrees of the suspension and have the right
degrees satisfy the laws of the brackets after a change by the signs of the décalage. -/
theorem bracketLaw_of_suspended
    (h : MixedWordLaw ℝ G (⨁ i, G i) l)
    (hd : ∀ (w : List (Σ i, G i)) i, degree i ≠ inputWeight w - 1 →
      l (slotInputs G w) i = 0) :
    BracketLaw G (applyDecalage G l) := by
  have hm : MultilinearLaw G l := ⟨h.add, h.smul⟩
  have h₀ : l [] = 0 := by
    apply DirectSum.ext
    intro i
    exact hd [] i (by
      simp only [degree, inputWeight, List.map_nil, List.sum_nil]
      omega)
  refine ⟨hm.applyDecalage, h₀, ?_, ?_⟩
  · intro v w i j x y
    rw [neg_koszul_mul]
    exact apply_decalageInputs_swap hm.zsmul i j x y _ (fun u z => h.swap u z i j x y) v w
  · intro w i hi
    have hn : degree i ≠ inputWeight w - 1 := by
      rw [degree, inputWeight_slots]
      omega
    rw [hm.applyDecalage_slots, DirectSum.smul_apply, hd w i hn, smul_zero]

end GlobalResolutions.Kernel.CE
