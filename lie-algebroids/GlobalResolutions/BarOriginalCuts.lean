module

public import GlobalResolutions.BarCutSeries
public import GlobalResolutions.BarOriginalFaces

@[expose] public section

/-!
# Cut products with one degree assignment on the original word

Read the front slots from the beginning of the word and the back slots
from the cut position. Their input labels and homogeneous degrees agree
with the original ones. A degree above the dimension of either face
annihilates the corresponding factor.
-/

open Set
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ}

/-- The cut and a choice of degree at every position before restriction. -/
abbrev OriginalCutIndex (r k : ℕ) :=
  Σ u : Cut k, Fin (blocks u.val.counts).length → Fin (r + 1)

namespace Cut

variable (u : Cut k)

theorem length_front : (blocks u.pair.1.val).length = u.val.start := by
  rw [u.front_pair, u.val.length_front]

theorem length_split :
    (blocks u.pair.1.val).length + (blocks u.pair.2.val).length = (blocks u.val.counts).length := by
  rw [u.front_pair, u.back_pair, ← List.length_append]
  exact congrArg List.length u.val.split

def frontPos (i : Fin (blocks u.pair.1.val).length) : Fin (blocks u.val.counts).length :=
  Fin.cast u.length_split (i.castAdd _)

def backPos (i : Fin (blocks u.pair.2.val).length) : Fin (blocks u.val.counts).length :=
  Fin.cast u.length_split (Fin.natAdd _ i)

@[simp] theorem frontPos_val (i : Fin (blocks u.pair.1.val).length) :
    (u.frontPos i).val = i.val := rfl

@[simp] theorem backPos_val (i : Fin (blocks u.pair.2.val).length) :
    (u.backPos i).val = u.val.start + i.val := by
  change (blocks u.pair.1.val).length + i.val = _
  rw [u.length_front]

theorem frontInput_original (i : Fin (blocks u.pair.1.val).length) :
    frontInput u.index (input u.pair.1.val i) = input u.val.counts (u.frontPos i) := by
  have h := getElem_congr u.front_labels (rfl : i.val = i.val)
    (by rw [List.length_map, labels_length]; exact i.isLt)
  rw [List.getElem_map, List.getElem_take] at h
  simp only [labels, List.getElem_ofFn] at h
  exact h

theorem backInput_original (i : Fin (blocks u.pair.2.val).length) :
    backInput u.index (input u.pair.2.val i) = input u.val.counts (u.backPos i) := by
  have h := getElem_congr u.back_labels (rfl : i.val = i.val)
    (by rw [List.length_map, labels_length]; exact i.isLt)
  rw [List.getElem_map, List.getElem_drop] at h
  simp only [labels, List.getElem_ofFn] at h
  exact h.trans (congrArg (input u.val.counts) (Fin.ext (u.backPos_val i).symm))

variable {V : Type*}

/-- Concatenate two assignments at the occurrence's actual cut position. -/
def splice (a : Fin (blocks u.pair.1.val).length → V)
    (b : Fin (blocks u.pair.2.val).length → V) : Fin (blocks u.val.counts).length → V :=
  Fin.append a b ∘ Fin.cast u.length_split.symm

theorem splice_front (a : Fin (blocks u.pair.1.val).length → V)
    (b : Fin (blocks u.pair.2.val).length → V) :
    u.splice a b ∘ u.frontPos = a := by
  funext i
  simp [splice, frontPos]

theorem splice_back (a : Fin (blocks u.pair.1.val).length → V)
    (b : Fin (blocks u.pair.2.val).length → V) :
    u.splice a b ∘ u.backPos = b := by
  funext i
  simp [splice, backPos]

theorem splice_original (a : Fin (blocks u.val.counts).length → V) :
    u.splice (a ∘ u.frontPos) (a ∘ u.backPos) = a := by
  funext i
  obtain ⟨j, rfl⟩ := (finCongr u.length_split).surjective i
  cases j using Fin.addCases with
  | left j => exact congrFun (u.splice_front _ _) j
  | right j => exact congrFun (u.splice_back _ _) j

/-- Include the two degree ranges into the ambient one in the order of the slots. -/
def joinDegrees (p q : ℕ) :
    CutDegrees p q u.index u.pair ↪ (Fin (blocks u.val.counts).length → Fin (p + q + 1)) where
  toFun a := u.splice (degreeEmbedding (Face.front p q).dim_le _ a.1)
    (degreeEmbedding (Face.back p q).dim_le _ a.2)
  inj' := by
    intro a b h
    refine Prod.ext ((degreeEmbedding (Face.front p q).dim_le _).injective ?_)
      ((degreeEmbedding (Face.back p q).dim_le _).injective ?_)
    · simpa only [splice_front] using congrArg (· ∘ u.frontPos) h
    · simpa only [splice_back] using congrArg (· ∘ u.backPos) h

end Cut

def cutEmbedding (p q k : ℕ) : CutExpansion p q k ↪ OriginalCutIndex (p + q) k :=
  (Function.Embedding.refl _).sigmaMap fun u => u.joinDegrees p q

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (p q : ℕ) (m : Fin k → ℤ) (f : Input k → Forms E A (p + q))

/-- Restrict each slot of one homogeneous word to the face on its own side. -/
def originalCutTerm (z : OriginalCutIndex (p + q) k) (x : E) : A :=
  (-1 : ℝ) ^ cutSign m z.1.index p q •
    ((Face.front p q).originalExpanded (frontDegrees m z.1.index) (f ∘ frontInput z.1.index)
       ⟨z.1.pair.1.val, z.2 ∘ z.1.frontPos⟩ x *
     (Face.back p q).originalExpanded (backDegrees m z.1.index) (f ∘ backInput z.1.index)
       ⟨z.1.pair.2.val, z.2 ∘ z.1.backPos⟩ x)

theorem originalCutTerm_embed (z : CutExpansion p q k) :
    originalCutTerm p q m f (cutEmbedding p q k z) = cutExpanded p q m f z := by
  rcases z with ⟨u, a, b⟩
  funext x
  change originalCutTerm p q m f
    ⟨u, u.splice (degreeEmbedding (Face.front p q).dim_le _ a)
      (degreeEmbedding (Face.back p q).dim_le _ b)⟩ x = _
  simp only [originalCutTerm, Cut.splice_front, Cut.splice_back, Face.originalExpanded_embed]
  rfl

private theorem originalCutTerm_zero_at (u : Cut k)
    (a : Fin (blocks u.val.counts).length → Fin (p + q + 1)) (ha : a ∉ range (u.joinDegrees p q)) :
    originalCutTerm p q m f ⟨u, a⟩ = 0 := by
  funext x
  by_cases hl : a ∘ u.frontPos ∈ range (degreeEmbedding (Face.front p q).dim_le _)
  · by_cases hr : a ∘ u.backPos ∈ range (degreeEmbedding (Face.back p q).dim_le _)
    · obtain ⟨b, hb⟩ := hl
      obtain ⟨c, hc⟩ := hr
      apply (ha ⟨(b, c), ?_⟩).elim
      exact (congrArg₂ u.splice hb hc).trans (u.splice_original a)
    · simp only [originalCutTerm, (Face.back p q).originalExpanded_zero _ _ _ _ hr,
        Pi.zero_apply, mul_zero, smul_zero]
  · simp only [originalCutTerm, (Face.front p q).originalExpanded_zero _ _ _ _ hl,
      Pi.zero_apply, zero_mul, smul_zero]

theorem originalCutTerm_zero (z : OriginalCutIndex (p + q) k)
    (hz : z ∉ range (cutEmbedding p q k)) : originalCutTerm p q m f z = 0 := by
  rcases z with ⟨u, a⟩
  refine originalCutTerm_zero_at p q m f u a ?_
  rintro ⟨b, rfl⟩
  exact hz ⟨⟨u, b⟩, rfl⟩

theorem cutTerm_eq_original_sum (u : Cut k) (x : E) :
    cutTerm p q m f u x = ∑ a : Fin (blocks u.val.counts).length → Fin (p + q + 1),
      originalCutTerm p q m f ⟨u, a⟩ x := by
  rw [cutTerm_eq_sum]
  exact Fintype.sum_of_injective (u.joinDegrees p q) (u.joinDegrees p q).injective _ _
    (fun a ha => congrFun (originalCutTerm_zero_at p q m f u a ha) x)
    (fun b => congrFun (originalCutTerm_embed p q m f ⟨u, b⟩).symm x)

theorem normal_original_cuts [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) :
    Normal P (originalCutTerm p q m f) (cuts p q m f) :=
  (normal_cuts_expanded p q m f hf hP).extend_zero (cutEmbedding p q k) _
    (originalCutTerm_embed p q m f) (originalCutTerm_zero p q m f)

end GlobalResolutions.Kernel.Bar
