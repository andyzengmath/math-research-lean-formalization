module

public import GlobalResolutions.BarEdgeBase
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The homogeneous edge kernel

The time reversals cancel the orientation sign pointwise almost everywhere.
With every slot a one-form, the remaining crossing exponent is the
unsuspension exponent of the inserted word. Only the bare sign survives.
-/

open MeasureTheory Set
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Edge

open TimeShuffle

variable {n k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem integral_get (w : List (ℝ → A)) (v : Fin n → ℝ → A)
    (h : w = List.ofFn v) :
    integral w = ∫ t in ordered n, (List.ofFn fun i => v i (t i)).prod := by
  have hn : w.length = n := by rw [h, List.length_ofFn]
  subst n
  have hv := List.ofFn_injective ((List.ofFn_get w).trans h)
  rw [← hv]
  rfl

theorem integral_ofFn (v : Fin n → ℝ → A) :
    integral (List.ofFn v) = ∫ t in ordered n, (List.ofFn fun i => v i (t i)).prod :=
  integral_get _ v rfl

private theorem integral_fst (F : Times n → A) :
    (∫ t, F t.1 ∂measure n 0) = ∫ t in ordered n, F t := by
  rw [measure, domain, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst,
    measureReal_def, Measure.restrict_apply_univ, cube_volume, ENNReal.toReal_one, one_smul]

private theorem crossing (m : Fin k → ℤ) (j : Counts k) :
    (∑ i, ((Finset.Ioi i).card : ℤ) * (slotDegree j m i - 1)) = inserted m j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.card_Ioi,
    show (blocks j).length - 1 - i.val = (blocks j).length - (i.val + 1) by omega]

private theorem raw_integral (f : Input k → Forms E A 1) (j : Counts k) (x : E) :
    (∫ t, Raw.topValue (q := fun _ => 1) (fun i => f (input j i) 1)
      (blocks j).length x t ∂measure (blocks j).length 0) = integral (letters j f x) := by
  rw [letters, labels, List.map_ofFn, integral_ofFn, ← integral_fst]
  let c : Input k → Coefficient E A 0 0 := fun i => f i 1
  have hs : chenExponent (fun _ : Fin (blocks j).length => 0) = (blocks j).length := by
    simp [chenExponent]
  refine integral_congr_ae ?_
  filter_upwards [topValue_edge_ae c (input j)] with t ht
  rw [hs] at ht
  exact (Raw.topValue_succ (r := fun _ => 0) c (input j) (blocks j).length x t).trans (ht x)

/-- Evaluate the expansion with all slots in degree one. Its suspended
version is exactly the ordered integral, even for noncommuting coefficients. -/
theorem expanded_edge (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (hj : 0 < (blocks j).length) (x : E) :
    expanded m f ⟨j, fun _ => 1⟩ x = (-1 : ℝ) ^ bare m • integral (letters j f x) := by
  simp only [expanded_succ, contribution, ite_eq_left hj, rawTerm, Fin.val_one, Nat.cast_one,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [raw_integral, crossing, inserted_eq, zpow_add₀ (by simp : (-1 : ℝ) ≠ 0),
    smul_smul, mul_left_comm, ← mul_zpow]
  simp

end GlobalResolutions.Kernel.Bar.Edge
