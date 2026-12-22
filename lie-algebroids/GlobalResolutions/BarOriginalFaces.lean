module

public import GlobalResolutions.BarBoundary
public import GlobalResolutions.BarVanishing

@[expose] public section

/-!
# Face terms with the original form degrees

Keep the choice of degree at every position of the original simplex
word. A component of degree above the face dimension pulls back to zero
as an alternating form. All other components give the ordinary expansion
on that face, including unary evaluation in dimension zero.
-/

open MeasureTheory Set
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open TimeShuffle

variable {r p k N : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Retain each slot and enlarge its range of form degrees. -/
def degreeEmbedding (h : p ≤ r) (N : ℕ) : (Fin N → Fin (p + 1)) ↪ (Fin N → Fin (r + 1)) where
  toFun a i := (a i).castLE (Nat.succ_le_succ h)
  inj' := fun _ _ he => funext fun i => Fin.castLE_injective _ (congrFun he i)

theorem mem_degreeEmbedding (h : p ≤ r) (a : Fin N → Fin (r + 1)) :
    a ∈ range (degreeEmbedding h N) ↔ ∀ i, (a i).val ≤ p := by
  constructor
  · rintro ⟨b, rfl⟩ i
    exact Nat.le_of_lt_succ (b i).isLt
  · intro ha
    exact ⟨fun i => ⟨(a i).val, Nat.lt_succ_of_le (ha i)⟩, rfl⟩

namespace Face

variable (e : Face r p) (m : Fin k → ℤ) (f : Input k → Forms E A r)

/-- Evaluate the pulled-back forms in their original degrees. The tangent
space of a vertex has a unique tuple of arguments of every length. -/
def originalExpanded : ExpansionIndex r k → E → A :=
  match p, e with
  | 0, e => fun z x =>
    if h : (blocks z.1).length = 1 then
      let i : Fin (blocks z.1).length := ⟨0, by omega⟩
      (-1 : ℝ) ^ chi z.1 m • e.pullForm (f (input z.1 i) (z.2 i)) (x, 0) 0
    else 0
  | d + 1, e => fun z x =>
    if 0 < (blocks z.1).length then
      (-1 : ℝ) ^ chi z.1 m •
        (-1 : ℝ) ^ (∑ i, ∑ j ∈ Finset.Ioi i, (slotDegree z.1 m i - (z.2 i).val) * (z.2 j).val) •
          ∫ t, Raw.topValue (q := fun i => (z.2 i).val)
            (fun i => e.pullForm (f (input z.1 i) (z.2 i))) (∑ i, (z.2 i).val) x t
              ∂measure (blocks z.1).length d
    else 0

theorem originalExpanded_embed (j : Counts k) (a : Fin (blocks j).length → Fin (p + 1)) :
    e.originalExpanded m f ⟨j, degreeEmbedding e.dim_le _ a⟩ =
      expanded m (fun u => e.pull (f u)) ⟨j, a⟩ := by
  cases p with
  | zero =>
    have ha : a = 0 := funext fun i => Fin.eq_zero (a i)
    subst a
    funext x
    by_cases h : (blocks j).length = 1
    · simp only [originalExpanded, expanded_zero, word_zero, vertexTerm, dite_eq_left h]
      exact congrArg ((-1 : ℝ) ^ chi j m • ·)
        (congrArg (fun v => e.pull (f (input j ⟨0, by omega⟩)) 0 (x, 0) v)
          (Subsingleton.elim 0 ![]))
    · simp only [originalExpanded, expanded_zero, word_zero, vertexTerm, dite_eq_right h]
  | succ d => rfl

/-- One degree above the dimension kills the actual pulled-back integrand. -/
theorem originalExpanded_high (j : Counts k) (a : Fin (blocks j).length → Fin (r + 1))
    (i : Fin (blocks j).length) (hi : p < (a i).val) :
    e.originalExpanded m f ⟨j, a⟩ = 0 := by
  funext x
  have hz := e.pullForm_eq_zero (f (input j i) (a i)) hi
  cases p with
  | zero =>
    by_cases h : (blocks j).length = 1
    · have hi' : (⟨0, h.symm ▸ Nat.zero_lt_one⟩ : Fin (blocks j).length) = i := by omega
      subst i
      simp only [originalExpanded, dite_eq_left h, hz, Pi.zero_apply, zero_apply, smul_zero]
    · simp only [originalExpanded, dite_eq_right h, Pi.zero_apply]
  | succ d =>
    have ht := topValue_zero_of_coefficient (a := fun s => (a s).val)
      (fun s => e.pullForm (f (input j s) (a s))) i hz (∑ s, (a s).val) x
    simp only [originalExpanded, ht, integral_zero, smul_zero, ite_self, Pi.zero_apply]

theorem originalExpanded_zero (j : Counts k) (a : Fin (blocks j).length → Fin (r + 1))
    (ha : a ∉ range (degreeEmbedding e.dim_le _)) :
    e.originalExpanded m f ⟨j, a⟩ = 0 := by
  rw [mem_degreeEmbedding] at ha
  obtain ⟨i, hi⟩ := not_forall.mp ha
  exact e.originalExpanded_high m f j a i (lt_of_not_ge hi)

theorem word_eq_original_sum (j : Counts k) (x : E) :
    word m (fun u => e.pull (f u)) j x =
      ∑ a : Fin (blocks j).length → Fin (r + 1), e.originalExpanded m f ⟨j, a⟩ x := by
  rw [word_eq_sum]
  let b := degreeEmbedding e.dim_le (blocks j).length
  exact Fintype.sum_of_injective b b.injective _ _
    (fun a ha => congrFun (e.originalExpanded_zero m f j a ha) x)
    (fun a => congrFun (e.originalExpanded_embed m f j a).symm x)

end Face

/-- Keep the omitted vertex and counts, and include all degrees through p
in the range of degrees through p + 1. -/
def faceEmbedding (p k : ℕ) :
    Fin (p + 2) × ExpansionIndex p k ↪ Fin (p + 2) × ExpansionIndex (p + 1) k :=
  (Function.Embedding.refl _).prodMap <|
    (Function.Embedding.refl _).sigmaMap fun j =>
      degreeEmbedding (Nat.le_succ p) (blocks j).length

variable (m : Fin k → ℤ) (f : Input k → Forms E A (p + 1))

/-- A term of the full coboundary labelled by the original word and all of its degrees. -/
def originalFaceTerm (z : Fin (p + 2) × ExpansionIndex (p + 1) k) (x : E) : A :=
  (-1 : ℝ) ^ z.1.val • (Face.omitVertex z.1).originalExpanded m f z.2 x

theorem originalFaceTerm_embed (z : Fin (p + 2) × ExpansionIndex p k) :
    originalFaceTerm m f (faceEmbedding p k z) = faceExpanded m f z := by
  rcases z with ⟨i, j, a⟩
  funext x
  exact congrArg ((-1 : ℝ) ^ i.val • ·)
    (congrFun ((Face.omitVertex i).originalExpanded_embed m f j a) x)

theorem originalFaceTerm_zero (z : Fin (p + 2) × ExpansionIndex (p + 1) k)
    (hz : z ∉ range (faceEmbedding p k)) : originalFaceTerm m f z = 0 := by
  rcases z with ⟨i, j, a⟩
  have ha : a ∉ range (degreeEmbedding (Nat.le_succ p) _) := by
    rintro ⟨b, rfl⟩
    exact hz ⟨(i, ⟨j, b⟩), rfl⟩
  funext x
  simp only [originalFaceTerm, (Face.omitVertex i).originalExpanded_zero m f j a ha,
    Pi.zero_apply, smul_zero]

theorem faceTerm_eq_original_sum (i : Fin (p + 2)) (j : Counts k) (x : E) :
    faceTerm m f (i, j) x =
      ∑ a : Fin (blocks j).length → Fin (p + 2), originalFaceTerm m f (i, ⟨j, a⟩) x := by
  change (-1 : ℝ) ^ i.val • word m (fun u => (Face.omitVertex i).pull (f u)) j x = _
  rw [Face.word_eq_original_sum, Finset.smul_sum]
  rfl

theorem normal_original_faces [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) :
    Normal P (originalFaceTerm m f) (faces m f) :=
  (normal_faces_expanded m f hf hP).extend_zero (faceEmbedding p k) _
    (originalFaceTerm_embed m f) (originalFaceTerm_zero m f)

end GlobalResolutions.Kernel.Bar
