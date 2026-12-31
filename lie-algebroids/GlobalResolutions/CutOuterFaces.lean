module

public import GlobalResolutions.UpperFaces

@[expose] public section

/-!
# The two outer ordinal faces at the extreme cuts

The back face after an empty front skips vertex zero. The front face
before an empty back retains every vertex through the penultimate one.
-/

namespace GlobalResolutions.Kernel.Upper

private theorem face_ext {p q : ℕ} {e g : Bar.Face p q}
    (h : ∀ i, (e.vertices i).val = (g.vertices i).val) : e = g :=
  congrArg Bar.Face.mk (DFunLike.ext _ _ fun i => Fin.ext (h i))

theorem backFace_omit_first (m : ℕ) :
    castTarget (congrArg (· + 2) (Nat.zero_add m)) (backFace 0 m) =
      Bar.Face.omitVertex (0 : Fin (m + 3)) := by
  apply face_ext
  intro i
  simp [Nat.add_comm]

theorem frontFace_omit_last (m : ℕ) :
    frontFace m 0 = Bar.Face.omitVertex (Fin.last (m + 2)) := by
  apply face_ext
  intro i
  simp [Fin.succAbove_last]

end GlobalResolutions.Kernel.Upper
