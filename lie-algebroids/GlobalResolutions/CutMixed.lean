module

public import GlobalResolutions.CutFactors
public import GlobalResolutions.CutSupport

@[expose] public section

/-!
# Vanishing of mixed summands

A direction from the other factor projects to zero before it
reaches the slot derivative. This applies to both times and heights.
-/

open GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (l + r) → ℕ} (f : ∀ i, Coefficient E A (a + b + 1) (q i))
    (x : E) (w : (Times l × Times a) × (Times r × Times b))

theorem supported_of_product_ne_zero (e : Assignment q (a + b))
    (h : (List.ofFn (jetFactors f x (axes l r a b) (blockJets w) e)).prod ≠ 0) :
    Supported q e := by
  constructor
  · rintro ⟨i, j⟩ y he
    apply h
    apply List.prod_eq_zero
    refine List.mem_ofFn.mpr ⟨i.castAdd r, ?_⟩
    rw [jetFactors, blockJets, Fin.append_left]
    apply ContinuousAlternatingMap.map_coord_zero _ j
    change e ⟨i.castAdd r, j⟩ = _ at he
    rw [he, axes_back]
    change (frontFace a b).linear ((slotJet i w.1).2 0) = 0
    rw [map_zero, map_zero]
  · rintro ⟨i, j⟩ y he
    apply h
    apply List.prod_eq_zero
    refine List.mem_ofFn.mpr ⟨i.natAdd l, ?_⟩
    rw [jetFactors, blockJets, Fin.append_right]
    apply ContinuousAlternatingMap.map_coord_zero _ j
    change e ⟨i.natAdd l, j⟩ = _ at he
    rw [he, axes_front]
    change (backFace a b).linear ((slotJet i w.2).2 0) = 0
    rw [map_zero, map_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
