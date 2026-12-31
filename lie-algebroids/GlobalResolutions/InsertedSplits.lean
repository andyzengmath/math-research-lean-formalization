module

public import GlobalResolutions.InsertedFaces

@[expose] public section

/-!
# The two restricted words at an insertion cut

The cut divides the list of letters at the recorded position.
Each factor retains its crossing sign. The front output of total
degree t contributes the binary sign and the graded cup sign.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {k d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The two faces may include a vertex, with the same formula for every split. -/
theorem split_expanded (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (r s : ℕ) (h : r + s = d + 1) (u : Cut k)
    (a : Fin (blocks u.val.counts).length → Fin (d + 2)) (x : E)
    (l : Face (d + 1) r) (b : Face (d + 1) s) (hl : ∀ j, (l.vertices j).val = j.val)
    (hb : ∀ j, (b.vertices j).val = r + j.val) :
    let w := letters m f u.val.counts a
    let U := w.take u.val.start
    let V := w.drop u.val.start
    let t := 1 + prefixDegree m u.val.counts u.val.start
    originalCutAtSplit m f r s h ⟨u, a⟩ x =
      (-1 : ℝ) ^ (bare m + t + (t - r) * s) •
        (((-1 : ℝ) ^ crossing (degrees U) • faceValue l U x) *
         ((-1 : ℝ) ^ crossing (degrees V) • faceValue b V x)) := by
  dsimp only
  rw [split_faces m f r s h u a x l b hl hb, face_expanded l _ _ _ _ u.pair.1.property x,
    face_expanded b _ _ _ _ u.pair.2.property x, FunctionWord.cut_sign, front_degree,
    (cut_letters m f u a).1, (cut_letters m f u a).2]

end GlobalResolutions.Kernel.Bar.Inserted
