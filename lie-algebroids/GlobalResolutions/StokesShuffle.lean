module

public import GlobalResolutions.IgusaTop

@[expose] public section

/-!
# Additivity in a direction of the signed shuffle sum

An assignment sends each direction to exactly one argument of one
factor. Multilinearity at that argument and in the ordered product
gives the two summands with their original shuffle weight.
-/

open Function

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {N d m : ℕ} {q : Fin N → ℕ}
    (f : ∀ i, Coefficient E A d (q i)) (r : ℕ) (x : E)

/-- A sum of vectors in one position distributes through the top coefficient. -/
theorem jetTop_update_add (v : Fin N ⊕ Fin m → V) (k : Fin N ⊕ Fin m) (a b : V)
    (u : Fin N → TangentJet V d) :
    jetTop f r x (update v k (a + b)) u =
      jetTop f r x (update v k a) u + jetTop f r x (update v k b) u := by
  classical
  unfold jetTop
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← smul_add]
  apply congrArg (fun c : A => shuffleWeight r e • c)
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
  let g (l : Fin N) := (f l (x, (u l).1)).compContinuousLinearMap (u l).2
  let factors (w : Fin N ⊕ Fin m → V) (l : Fin N) := g l (fun h => w (e ⟨l, h⟩))
  let args (h : Fin (q i)) := v (e ⟨i, h⟩)
  have h (z : V) : factors (update v (e ⟨i, j⟩) z) =
      update (factors v) i (g i (update args j z)) := by
    refine eq_update_iff.mpr ⟨?_, ?_⟩
    · exact congrArg (g i) (update_comp_eq_of_injective' v
        (f := fun s => e ⟨i, s⟩) (e.injective.comp sigma_mk_injective) j z)
    · intro l hl
      apply congrArg (g l)
      funext s
      exact update_of_ne (fun he => hl (congrArg Sigma.fst (e.injective he))) _ _
  change (List.ofFn (factors (update v (e ⟨i, j⟩) (a + b)))).prod =
    (List.ofFn (factors (update v (e ⟨i, j⟩) a))).prod +
      (List.ofFn (factors (update v (e ⟨i, j⟩) b))).prod
  rw [h, h, h, (g i).map_update_add]
  exact (MultilinearMap.mkPiAlgebraFin ℝ N A).map_update_add (factors v) i _ _

/-- The same identity in the concatenated list of directions. -/
theorem jetTop_update_add_fin (v : Fin (N + m) → V) (k : Fin (N + m)) (a b : V)
    (u : Fin N → TangentJet V d) :
    jetTop f r x (update v k (a + b) ∘ finSumFinEquiv) u =
      jetTop f r x (update v k a ∘ finSumFinEquiv) u +
        jetTop f r x (update v k b ∘ finSumFinEquiv) u := by
  simp only [update_comp_equiv]
  exact jetTop_update_add f r x _ _ a b u

end GlobalResolutions.Kernel.TimeShuffle.Raw
