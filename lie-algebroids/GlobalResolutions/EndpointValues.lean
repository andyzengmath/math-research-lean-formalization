module

public import GlobalResolutions.InnerFaces

@[expose] public section

/-!
# The factors at the two vertices

Evaluate a letter on zero directions at a vertex. In degree zero
the direction list is empty. A positive degree gives zero. The
other letters retain their own order on the entire simplex.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {n d k : ℕ}

/-- The value of the letter on the indicated vertex. -/
def vertexValue (g : Coefficient E A d k) (x : E) (j : Fin (d + 2)) : A :=
  g (x, Bar.vertex j) 0

theorem vertexValue_zeroForm (g : Coefficient E A d 0) (x : E) (j : Fin (d + 2)) :
    vertexValue g x j = g (x, Bar.vertex j) ![] := by
  exact congrArg (g (x, Bar.vertex j)) (Subsingleton.elim _ _)

theorem vertexValue_positive (g : Coefficient E A d k) (x : E) (j : Fin (d + 2))
    (hk : 0 < k) : vertexValue g x j = 0 :=
  ContinuousAlternatingMap.map_coord_zero _ ⟨0, hk⟩ rfl

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A d (q i)) (x : E)

/-- Vertex zero multiplies the signed tail integral on the left. -/
def firstProduct : A :=
  vertexValue (f 0) x 0 * wordIntegral (q := fun i : Fin n => q i.succ) (fun i => f i.succ) x

/-- The last vertex multiplies the signed initial integral on the right. -/
def lastProduct : A :=
  wordIntegral (q := fun i : Fin n => q i.castSucc) (fun i => f i.castSucc) x *
    vertexValue (f (Fin.last n)) x (Fin.last (d + 1))

theorem firstProduct_zero (hq : 0 < q 0) : firstProduct f x = 0 := by
  rw [firstProduct, vertexValue_positive _ _ _ hq, zero_mul]

theorem lastProduct_zero (hq : 0 < q (Fin.last n)) : lastProduct f x = 0 := by
  rw [lastProduct, vertexValue_positive _ _ _ hq, mul_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
