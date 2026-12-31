module

public import GlobalResolutions.ScalarEdgeLists
public import GlobalResolutions.ScalarEdgeIntegral
public import GlobalResolutions.EndpointValues

@[expose] public section

/-!
# The two end terms on the edge

The reversed time starts at the last vertex. The final letter acts
on the right there, and the initial letter acts on the left at vertex
zero. A single letter gives both terms.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {n k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem value_at_zero (g : Coefficient E A 0 k) (x : E) :
    value g x 0 = Endpoint.vertexValue g x (Fin.last 1) := by
  have h : (fun _ : Fin 1 => (1 : ℝ) - 0) = Bar.vertex (Fin.last 1) := by
    funext i
    simp only [Bar.vertex, sub_zero, Fin.castSucc_lt_last, ite_true]
  rw [value, Endpoint.vertexValue, h]

private theorem value_at_one (g : Coefficient E A 0 k) (x : E) :
    value g x 1 = Endpoint.vertexValue g x 0 := by
  have h : (fun _ : Fin 1 => (1 : ℝ) - 1) = Bar.vertex (0 : Fin 2) := by
    funext i
    simp [Bar.vertex]
  rw [value, Endpoint.vertexValue, h]

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A 0 (q i)) (x : E)

/-- Endpoint contribution from differentiating the indicated slot. -/
def ends (i : Fin (n + 1)) : A :=
  Bar.Edge.endpoints (before (factors f x) i) (value (f i) x) (after (factors f x) i)

private theorem ends_at (i : Fin (n + 1)) :
    ends f x i = (if i = Fin.last n then Endpoint.lastProduct f x else 0) -
      (if i = 0 then Endpoint.firstProduct f x else 0) := by
  have hr : after (factors f x) i = [] ↔ i = Fin.last n := by
    rw [after, List.drop_eq_nil_iff, List.length_ofFn, Fin.ext_iff, Fin.val_last]
    omega
  have hl : before (factors f x) i = [] ↔ i = 0 := by
    rw [before, ← List.length_eq_zero_iff, List.length_take, List.length_ofFn,
      Fin.ext_iff, Fin.val_zero]
    omega
  rw [ends, Bar.Edge.endpoints]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine ite_congr (propext hr) ?_ (fun _ => rfl)
    rintro rfl
    rw [before_last, value_at_zero, Endpoint.lastProduct, wordIntegral_eq]
    rfl
  · refine ite_congr (propext hl) ?_ (fun _ => rfl)
    rintro rfl
    rw [after_zero, value_at_one, Endpoint.firstProduct, wordIntegral_eq]
    rfl

theorem sum_ends :
    (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • ends f x i) =
      -Endpoint.firstProduct f x +
        (-1 : ℝ) ^ suspendedPrefix q (Fin.last n) • Endpoint.lastProduct f x := by
  have hz : suspendedPrefix q 0 = 0 := by
    simp [suspendedPrefix, ← Finset.filter_gt_eq_Iio]
  simp only [ends_at, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hz, zpow_zero, one_smul]
  rw [sub_eq_neg_add]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
