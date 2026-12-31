module

public import GlobalResolutions.ScalarCut

@[expose] public section

/-!
# Interior vertices of the scalar cup product

At the common vertex j+1 the two faces have positive dimensions.
The front and back integrals use j and m−j height parameters,
respectively, and the same restricted letters as the upper trace.
-/

open GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {N n l r m a b s : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem splitProduct_interior (hn : l + r = N) (hm : a + b = m)
    (hp : a + 1 + s = m + 2) {q : Fin N → ℕ}
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) :
    splitProduct hn hp f x =
      wordIntegral (Cut.frontFormsOfEq hn hm f) x * wordIntegral (Cut.backFormsOfEq hn hm f) x := by
  have hs : s = b + 1 := by omega
  subst s m
  rfl

theorem cutAt_interior {q : Fin (n + 1) → ℕ}
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) (i : Fin n) (j : Fin (m + 1)) :
    cutAt f x i j.succ.castSucc = faceProduct f x j i.succ.castSucc :=
  splitProduct_interior (split_length i.succ.castSucc) (split_length j)
    (split_length j.succ.castSucc) f x

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
