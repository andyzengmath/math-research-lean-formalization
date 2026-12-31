module

public import GlobalResolutions.InsertedSplits
public import GlobalResolutions.InsertedRestriction
public import GlobalResolutions.InsertedPrefixes

@[expose] public section

/-!
# The signed cut sum of an inserted word

A nonzero face value fixes its simplex degree. At such degrees the
binary sign and the graded cup sign combine with the two crossing
signs to give the crossing of the whole word and the scalar prefix
sign. The common minus sign comes from subtracting the cut sum.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {k d r s : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The ordered product of the prefix and suffix values on the two faces meeting at vertex r. -/
def splitValue (w : List (Letter E A d)) (x : E) (i : ℕ) (r : Fin (d + 2)) : A :=
  faceValue (Upper.castTarget (Upper.split_length r) (Face.front r.val (d + 1 - r.val)))
    (w.take i) x *
  faceValue (Upper.castTarget (Upper.split_length r) (Face.back r.val (d + 1 - r.val)))
    (w.drop i) x

private theorem product_sign (a : ℤ) (l : Face (d + 1) r) (b : Face (d + 1) s)
    (u v : List (Letter E A d)) (x : E) :
    let t := 1 + weight (degrees u)
    (-((-1 : ℝ) ^ (a + t + (t - r) * s) •
      (((-1 : ℝ) ^ crossing (degrees u) • faceValue l u x) *
       ((-1 : ℝ) ^ crossing (degrees v) • faceValue b v x)))) =
      (-1 : ℝ) ^ a • (-1 : ℝ) ^ crossing (degrees (u ++ v)) •
        (-1 : ℝ) ^ excess (degrees u) • (faceValue l u x * faceValue b v x) := by
  dsimp only
  by_cases hl : faceValue l u x = 0
  · simp [hl]
  by_cases hb : faceValue b v x = 0
  · simp [hb]
  have h := cut_sign (degrees u) (degrees v) r s (faceValue_degree l u x hl)
    (faceValue_degree b v x hb)
  have hd : degrees (u ++ v) = degrees u ++ degrees v := List.map_append
  rw [hd, add_assoc, zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), mul_smul, ← smul_neg]
  congr 1
  rw [← neg_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, h, mul_smul]

variable (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2)) (x : E)

/-- Keep the position in the original word and the common vertex as independent labels. -/
theorem cut_expanded (i : Fin ((blocks j).length - 1)) (r : Fin (d + 2)) :
    let w := letters m f j a
    (-allCutTerm m f (r, ⟨atCut j i, a⟩) x) =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees w) •
        (-1 : ℝ) ^ excess (degrees (w.take (i.val + 1))) • splitValue w x (i.val + 1) r := by
  dsimp only
  rw [allCutTerm, split_expanded m f r.val (d + 1 - r.val) (Upper.split_length r)
      (atCut j i) a x (Upper.castTarget (Upper.split_length r) (Face.front _ _))
      (Upper.castTarget (Upper.split_length r) (Face.back _ _))
      (fun _ => by simp) (fun _ => by simp)]
  dsimp only [atCut]
  rw [← weight_take m f j a, product_sign, List.take_append_drop]
  rfl

/-- Collect the simplex splits at each proper cut, including the two vertex products. -/
theorem cuts_expanded :
    let w := letters m f j a
    (-cutOriginalGroup m f ⟨j, a⟩ x) =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees w) •
        ∑ i : Fin ((blocks j).length - 1),
          (-1 : ℝ) ^ excess (degrees (w.take (i.val + 1))) •
            ∑ r, splitValue w x (i.val + 1) r := by
  dsimp only
  rw [cutOriginalGroup, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, cut_expanded, Finset.smul_sum]

end GlobalResolutions.Kernel.Bar.Inserted
