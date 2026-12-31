module

public import GlobalResolutions.MCFormValues

@[expose] public section

/-!
# Relative one-forms from families of linear maps

Expand in simplex coordinates. Smoothness in each fixed direction
gives the coefficient functions, and the relative differential gives
the coordinate covectors. In dimension zero the sum is empty.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {p : ℕ}

variable {w : E × Times p → Times p →ₗ[ℝ] ℝ}
    (hw : ∀ v : Times p, SmoothParameter (fun z => w z v) (P ×ˢ ordered p) univ)

/-- The relative one-form whose value at each point is the given linear map. -/
def ofLinear : Space P p :=
  ∑ i : Fin p, ofFunction (hw (Pi.single i 1)) * d P p (ofFunction
    (SmoothParameter.of_contDiff (mapsTo_univ (fun z : E × Times p => z.2 i) _)
      ((ContinuousLinearMap.proj i : Times p →L[ℝ] ℝ).contDiff.comp contDiff_snd)))

theorem ofLinear_mem : ofLinear hw ∈ part P p 1 := by
  unfold ofLinear
  refine Submodule.sum_mem _ fun i _ => ?_
  exact mul_mem (ofFunction_mem _) (d_mem (ofFunction_mem _))

theorem oneValue_ofLinear (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (ofLinear hw) = w (x.val, t.val) v := by
  rw [ofLinear, map_sum]
  calc
    _ = ∑ i : Fin p, v i • w (x.val, t.val) (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [oneValue_mul (ofFunction_mem _), point_ofFunction, oneValue_d_ofFunction]
      let L : Times p →L[ℝ] ℝ := ContinuousLinearMap.proj i
      change w (x.val, t.val) _ * fderivWithin ℝ L (ordered p) t.val v = _
      rw [L.fderivWithin (uniqueDiffOn_ordered p _ t.property), smul_eq_mul, mul_comm]
      rfl
    _ = w (x.val, t.val) v := by
      simp_rw [← map_smul, ← map_sum]
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

end GlobalResolutions.Kernel.Bar.ScalarFamily
