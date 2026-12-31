module

public import GlobalResolutions.CutFactors
public import GlobalResolutions.CutDegreeSupport

@[expose] public section

/-!
# The two face restrictions in the original word

A split of the times fixes the restrictions of the degree function.
A split of the heights specifies the two faces, including their common vertex.
-/

open GlobalResolutions.Kernel.Upper

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b N m : ℕ}

def frontEmbedding (hm : a + b = m) : Bar.Face (m + 2) (a + 1) :=
  castTarget (congrArg (· + 2) hm) (frontFace a b)

def backEmbedding (hm : a + b = m) : Bar.Face (m + 2) (b + 1) :=
  castTarget (congrArg (· + 2) hm) (backFace a b)

@[simp] theorem frontEmbedding_val (hm : a + b = m) (i : Fin (a + 2)) :
    ((frontEmbedding hm).vertices i).val = i.val := by
  simp [frontEmbedding]

@[simp] theorem backEmbedding_val (hm : a + b = m) (i : Fin (b + 2)) :
    ((backEmbedding hm).vertices i).val = a + 1 + i.val := by
  simp [backEmbedding]

theorem common_vertex (hm : a + b = m) :
    (frontEmbedding hm).vertices (Fin.last (a + 1)) = (backEmbedding hm).vertices 0 := by
  apply Fin.ext
  simp

variable (hn : l + r = N) (hm : a + b = m) {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i))

def frontFormsOfEq (i : Fin l) :
    Coefficient E A a (frontDegree (q ∘ Fin.cast hn) i) :=
  (frontEmbedding hm).pullForm (f (Fin.cast hn (i.castAdd r)))

def backFormsOfEq (i : Fin r) :
    Coefficient E A b (backDegree (q ∘ Fin.cast hn) i) :=
  (backEmbedding hm).pullForm (f (Fin.cast hn (i.natAdd l)))

theorem surplus_back_cut (q : Fin N → ℕ) :
    surplus (backDegree (q ∘ Fin.cast hn)) = surplus q - prefixSurplus q l := by
  subst N
  rw [surplus_split q, prefixSurplus, ← surplus_front q, add_sub_cancel_left]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
