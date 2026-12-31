module

public import GlobalResolutions.CutAssignment
public import GlobalResolutions.CollisionFactors
public import GlobalResolutions.UpperBlockTop

@[expose] public section

/-!
# The two ordered products in a supported summand

For an assignment obtained from two shorter assignments, every
argument reaches its own factor. The face maps act on the values
and their linear parts act on the arguments.
-/

open GlobalResolutions.Kernel.Upper

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (l + r) → ℕ}

/-- The first l letters restricted to the leading simplex. -/
def frontForms (a b : ℕ) (f : ∀ i, Coefficient E A (a + b + 1) (q i))
    (i : Fin l) : Coefficient E A a (frontDegree q i) :=
  (frontFace a b).pullForm (f (i.castAdd r))

/-- The last r letters restricted to the trailing simplex. -/
def backForms (a b : ℕ) (f : ∀ i, Coefficient E A (a + b + 1) (q i))
    (i : Fin r) : Coefficient E A b (backDegree q i) :=
  (backFace a b).pullForm (f (i.natAdd l))

@[simp] theorem axes_front (u : Fin l ⊕ Fin a) :
    axes l r a b (frontAxis r b u) = (direction u, 0) := by
  cases u <;> simp [frontAxis]

@[simp] theorem axes_back (v : Fin r ⊕ Fin b) :
    axes l r a b (backAxis l a v) = (0, direction v) := by
  cases v <;> simp [backAxis]

variable (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (x : E)
    (w : (Times l × Times a) × (Times r × Times b))
    (u : Assignment (frontDegree q) a) (v : Assignment (backDegree q) b)

/-- The factors of the combined assignment form the concatenation of the two lists. -/
theorem combine_factors :
    jetFactors f x (axes l r a b) (blockJets w) (combine q u v) =
      Fin.append (fun i => block (frontForms a b f) u i x w.1)
        (fun j => block (backForms a b f) v j x w.2) := by
  funext k
  cases k using Fin.addCases with
  | left i =>
    rw [jetFactors, blockJets, Fin.append_left, Fin.append_left]
    apply congrArg (f (i.castAdd r) _)
    funext j
    rw [show (⟨i.castAdd r, j⟩ : Args q) = frontArg q ⟨i, j⟩ by rfl,
      combine_front, axes_front]
    rfl
  | right i =>
    rw [jetFactors, blockJets, Fin.append_right, Fin.append_right]
    apply congrArg (f (i.natAdd l) _)
    funext j
    rw [show (⟨i.natAdd l, j⟩ : Args q) = backArg q ⟨i, j⟩ by rfl,
      combine_back, axes_back]
    rfl

/-- The front product multiplies the back product on the left. -/
theorem combine_product :
    (List.ofFn (jetFactors f x (axes l r a b) (blockJets w) (combine q u v))).prod =
      blockProduct (frontForms a b f) u x w.1 * blockProduct (backForms a b f) v x w.2 := by
  rw [combine_factors, List.ofFn_fin_append, List.prod_append]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
