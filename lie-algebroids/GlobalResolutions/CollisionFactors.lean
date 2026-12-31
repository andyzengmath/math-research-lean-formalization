module

public import GlobalResolutions.CollisionProduct
public import GlobalResolutions.CollisionRefinement
public import GlobalResolutions.IgusaTangents
public import GlobalResolutions.MergedWord
public import GlobalResolutions.OrderedWedge

@[expose] public section

/-!
# Ordered factors on a collision face

The two adjacent letters use the same sample and its derivative.
Every other factor is fixed while we sum over shuffles of the pair.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N n d m : ℕ} {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluate each factor on its assigned directions at the given jets. -/
def jetFactors {q : Fin N → ℕ} (f : ∀ j, Coefficient E A d (q j)) (x : E)
    (v : Fin N ⊕ Fin m → V) (t : Fin N → TangentJet V d) (e : Assignment q m)
    (j : Fin N) : A :=
  f j (x, (t j).1) (fun a => (t j).2 (v (e ⟨j, a⟩)))

variable {q : Fin (n + 1) → ℕ} (f : ∀ j, Coefficient E A d (q j)) (x : E)
    (v : Fin n ⊕ Fin (m + 1) → V) (t : Fin n → TangentJet V d)

/-- For one shuffle, replace the marked factor by the two original values in order. -/
theorem Refines.product_eq {i : Fin n} {e : Assignment q m}
    {u : Assignment (mergedDegree q i) (m + 1)}
    {s : Bar.BlockShuffle (q i.castSucc) (q i.succ)} (h : Refines i e u s) :
    (List.ofFn (jetFactors f x (v ∘ faceAxis n m) (t ∘ foldSlot i) e)).prod =
      productAt (jetFactors (mergedWord f i) x v t u) i
        (f i.castSucc (x, (t i).1) (fun a => (t i).2 (v (u ⟨i, mergedPos q i (s.first a)⟩))) *
          f i.succ (x, (t i).1) (fun b => (t i).2 (v (u ⟨i, mergedPos q i (s.second b)⟩)))) := by
  rw [productAt_merge i _ (jetFactors (mergedWord f i) x v t u) ?_]
  · simp only [jetFactors, Function.comp_apply, foldSlot_left, foldSlot_right, h.left, h.right]
  · intro j hj
    simp only [jetFactors, Function.comp_def, foldSlot_retain, h.retain hj, mergedWord_ne f hj]

/-- Summing the refinements recovers the ordered product with the adjacent wedge. -/
theorem sum_refined_product (i : Fin n) (u : Assignment (mergedDegree q i) (m + 1))
    (e : Bar.BlockShuffle (q i.castSucc) (q i.succ) → Assignment q m)
    (h : ∀ s, Refines i (e s) u s) :
    (∑ s, (-1 : ℝ) ^ s.inversions •
      (List.ofFn (jetFactors f x (v ∘ faceAxis n m) (t ∘ foldSlot i) (e s))).prod) =
      (List.ofFn (jetFactors (mergedWord f i) x v t u)).prod := by
  let c := jetFactors (mergedWord f i) x v t u
  refine Eq.trans ?_ (productAt_self c i)
  have hi : c i = _ := mergedWord_self f i (x, (t i).1) (fun a => (t i).2 (v (u ⟨i, a⟩)))
  rw [hi, Bar.wedge_shuffle, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, (h s).product_eq f x v t]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
