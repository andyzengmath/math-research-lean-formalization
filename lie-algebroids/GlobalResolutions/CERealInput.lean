module

public import GlobalResolutions.CEWordQuotient
public import GlobalResolutions.CEGradedComm

@[expose] public section

/-!
# Real and coefficient-linear suspended inputs

The change of scalars sends each real word to the same word over the
coefficient ring. A real cochain factors uniquely through this map when
it respects the coefficient action in every input slot. In positive
weight a coefficient can be absorbed into the first letter.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
    [∀ i, IsScalarTower ℝ A (G i)]

/-- The canonical real algebra map on suspended inputs. -/
def inputMap : Split ℝ G →ₐ[ℝ] Split A G :=
  lift ℝ G (fun i => (symbol A G i).restrictScalars ℝ)
    (symbol_mul A G)

theorem inputMap_coeff (r : ℝ) :
    inputMap A G (algebraMap ℝ (Split ℝ G) r) =
      algebraMap A (Split A G) (algebraMap ℝ A r) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ A (Split A G)]

theorem inputMap_symbol (i : ℕ) (x : G i) :
    inputMap A G (symbol ℝ G i x) = symbol A G i x := by
  exact lift_symbol ℝ G (T := Split A G) (fun j => (symbol A G j).restrictScalars ℝ) _ i x

theorem inputMap_wordValue (w : List (Σ i, G i)) :
    inputMap A G (wordValue ℝ w) = wordValue A w := by
  induction w with
  | nil => rw [wordValue_nil, wordValue_nil, map_one]
  | cons x w ih =>
    obtain ⟨i, x⟩ := x
    rw [wordValue_cons, map_mul, inputMap_symbol, ih, wordValue_cons]

theorem inputMap_homogeneous {d : ℤ} {z : Split ℝ G} (hz : Homogeneous ℝ G d z) :
    Homogeneous A G d (inputMap A G z) := by
  induction hz with
  | zero d =>
    rw [map_zero]
    exact .zero d
  | coeff r =>
    rw [inputMap_coeff]
    exact .coeff _
  | gen i x =>
    rw [inputMap_symbol]
    exact .gen i x
  | add _ _ hx hy =>
    rw [map_add]
    exact .add hx hy
  | mul _ _ hx hy =>
    rw [map_mul]
    exact .mul hx hy

/-- Every input of positive weight has a real representative of the same weight. -/
theorem inputMap_surjective_pos (z : Split A G) {d : ℤ} (hz : Homogeneous A G d z)
    (hd : 0 < d) : ∃ y, Homogeneous ℝ G d y ∧ inputMap A G y = z := by
  suffices h : ∀ a : A, ∃ y, Homogeneous ℝ G d y ∧ inputMap A G y = a • z by
    simpa only [one_smul] using h 1
  refine hz.word_induction
    (P := fun e t => 0 < e → ∀ a : A, ∃ y, Homogeneous ℝ G e y ∧ inputMap A G y = a • t)
    ?_ ?_ ?_ ?_ hd
  · intro e _ a
    exact ⟨0, .zero e, by rw [map_zero, smul_zero]⟩
  · intro w hw a
    cases w with
    | nil => simp [inputWeight] at hw
    | cons x w =>
      obtain ⟨i, x⟩ := x
      refine ⟨wordValue ℝ (⟨i, a • x⟩ :: w),
        wordValue_homogeneous ℝ (⟨i, a • x⟩ :: w), ?_⟩
      rw [inputMap_wordValue, wordValue_cons, map_smul, smul_mul_assoc, wordValue_cons]
  · intro b _ _ ih he a
    rw [smul_smul]
    exact ih he (a * b)
  · intro e x y hx hy he a
    obtain ⟨u, hu, ru⟩ := hx he a
    obtain ⟨v, hv, rv⟩ := hy he a
    exact ⟨u + v, .add hu hv, by rw [map_add, ru, rv, smul_add]⟩

variable (M : Type*) [AddCommGroup M] [Module A M] [Module ℝ M]

/-- On coefficients the lift extends the value of the empty word by scalar multiplication. -/
theorem geometric_lift_coeff {L : Split ℝ G →ₗ[ℝ] M} {F : Split A G →ₗ[A] M}
    (h : ∀ z, F (inputMap A G z) = L z) (a : A) :
    F (algebraMap A (Split A G) a) = a • L 1 := by
  have h₁ := h 1
  rw [map_one] at h₁
  rw [← mul_one (algebraMap A (Split A G) a), ← Algebra.smul_def, map_smul, h₁]

/-- A real cochain descends uniquely precisely when each slot is coefficient-linear. -/
theorem geometric_lift_iff [IsScalarTower ℝ A M] (L : Split ℝ G →ₗ[ℝ] M) :
    (∃! F : Split A G →ₗ[A] M, ∀ z, F (inputMap A G z) = L z) ↔
      (∀ (v w : List (Σ i, G i)) i (a : A) (x : G i),
        L (wordValue ℝ (v ++ ⟨i, a • x⟩ :: w)) =
          a • L (wordValue ℝ (v ++ ⟨i, x⟩ :: w))) := by
  constructor
  · rintro ⟨F, hF, _⟩ v w i a x
    rw [← hF, ← hF, inputMap_wordValue, inputMap_wordValue]
    exact (wordLaw_of_linear A G M F).smul v w i a x
  · intro h
    have hL := wordLaw_of_linear ℝ G M L
    let f : wordForms A G M := ⟨fun w => L (wordValue ℝ w),
      (mem_wordForms A G M).mpr ⟨hL.add, h, hL.swap⟩⟩
    refine ⟨extendWords A G M f, ?_, ?_⟩
    · have he : ((extendWords A G M f).restrictScalars ℝ).comp (inputMap A G).toLinearMap = L := by
        apply word_ext ℝ G M
        intro w
        change extendWords A G M f (inputMap A G (wordValue ℝ w)) = L (wordValue ℝ w)
        rw [inputMap_wordValue, extendWords_apply]
      exact fun z => LinearMap.congr_fun he z
    · intro K hK
      apply word_ext A G M
      intro w
      rw [extendWords_apply]
      simpa only [inputMap_wordValue] using hK (wordValue ℝ w)

end GlobalResolutions.Kernel.CE
