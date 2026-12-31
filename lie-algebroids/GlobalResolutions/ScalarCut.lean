module

public import GlobalResolutions.ScalarComponent

@[expose] public section

/-!
# The ordered cup product on a pair of faces

Split the word and the simplex independently. The common vertex is
the last vertex of the front face and the first of the back face.
Either face may be a vertex.
-/

open GlobalResolutions.Kernel.Upper

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {N n p l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The product on faces of dimensions a and b with l and r letters. -/
def splitProduct (hn : l + r = N) (hp : a + b = p) {q : Fin N → ℕ}
    (f : ∀ i, Bar.Form E A p (q i)) (x : E) : A :=
  component (q := Cut.frontDegree (q ∘ Fin.cast hn))
    (fun j => (castTarget hp (Bar.Face.front a b)).pullForm (f (Fin.cast hn (j.castAdd r)))) x *
  component (q := Cut.backDegree (q ∘ Fin.cast hn))
    (fun j => (castTarget hp (Bar.Face.back a b)).pullForm (f (Fin.cast hn (j.natAdd l)))) x

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Bar.Form E A p (q i)) (x : E)

/-- Split after i+1 letters and use the two faces meeting at vertex v. -/
def cutAt (i : Fin n) (v : Fin (p + 1)) : A :=
  splitProduct (split_length i.succ.castSucc) (split_length v) f x

theorem cutAt_support {i : Fin n} {v : Fin (p + 1)} (h : cutAt f x i v ≠ 0) :
    1 + suspendedPrefix q i.succ = (v.val : ℤ) ∧
    1 + (Cut.surplus q - suspendedPrefix q i.succ) = ((p - v.val : ℕ) : ℤ) := by
  rw [cutAt, splitProduct] at h
  have hf := component_degree (left_ne_zero_of_mul h)
  have hb := component_degree (right_ne_zero_of_mul h)
  rw [Cut.surplus_front_of_eq, Fin.val_castSucc] at hf
  rw [Cut.surplus_back_cut, Fin.val_castSucc, Cut.prefixSurplus_val] at hb
  refine ⟨?_, hb⟩
  rw [← Cut.prefixSurplus_val, Cut.prefixSurplus]
  exact hf

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
