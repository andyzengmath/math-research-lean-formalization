module

public import GlobalResolutions.IgusaTop

@[expose] public section

/-!
# Scaling the directions of a top coefficient

Every assignment uses each direction once. Its scalar factors collect
into a single product while the coefficients stay in word order.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d m : ℕ} {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem product_scale (c : Fin N → ℝ) (g : Fin N → A) :
    (List.ofFn fun i => c i • g i).prod = (∏ i, c i) • (List.ofFn g).prod :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ N A).map_smul_univ c g

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Fin N → ℕ}
    (f : ∀ i, Coefficient E A d (q i)) (r : ℕ) (x : E)
    (v : Fin N ⊕ Fin m → V) (u : Fin N → TangentJet V d)

/-- Scale each direction independently, allowing zero and negative factors. -/
theorem jetTop_scale (c : Fin N ⊕ Fin m → ℝ) :
    jetTop f r x (fun a => c a • v a) u = (∏ a, c a) • jetTop f r x v u := by
  rw [jetTop, jetTop, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := e.prod_comp c
  rw [Fintype.prod_sigma] at h
  simp only [orderedProduct, map_smul, ContinuousAlternatingMap.map_smul_univ, product_scale, h]
  exact smul_comm _ _ _

/-- A common time speed contributes once for each time slot. -/
theorem jetTop_scale_times (c : ℝ) :
    jetTop f r x (fun a => Sum.elim (fun _ => c) (fun _ => 1) a • v a) u =
      c ^ N • jetTop f r x v u := by
  rw [jetTop_scale]
  simp [Fintype.prod_sum_type]

end GlobalResolutions.Kernel.TimeShuffle.Raw
