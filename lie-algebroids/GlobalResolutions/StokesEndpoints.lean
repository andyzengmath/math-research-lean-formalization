module

public import GlobalResolutions.StokesWordTraces

@[expose] public section

/-!
# Endpoint terms of the clipped word

The first and last time faces fix a sample at a vertex. The derivative
of the restricted sample vanishes throughout the parameter box, so any
positive-degree form in that slot kills the corresponding trace.
-/

open Set MeasureTheory GlobalResolutions.Kernel.Stokes

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ}

/-- At a corner, uniqueness on the full box determines the derivative
when it exists. Otherwise `fderiv` takes its default value zero. -/
private theorem fderiv_zero_on_box {d : ℕ} {F : Times n × Times d → Times (d + 1)}
    {w : Times n × Times d} (hw : w ∈ domain n d) (p : Times (d + 1))
    (hF : EqOn F (fun _ => p) (cube n ×ˢ cube d)) : fderiv ℝ F w = 0 := by
  by_cases hd : DifferentiableAt ℝ F w
  · have hm : w ∈ cube n ×ˢ cube d := ⟨hw.1.1, hw.2⟩
    exact (uniqueDiffOn_box n d w hm).eq hd.hasFDerivAt.hasFDerivWithinAt
      ((hasFDerivAt_const p w).hasFDerivWithinAt.congr hF (hF hm))
  · exact fderiv_zero_of_not_differentiableAt hd

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E)
    {w : Times n × Times (m + 1)}

private theorem timeTop_zero_of_constant (k : Fin (n + 2)) (i : Fin (n + 1)) (hq : 0 < q i)
    (p : Times (m + 2))
    (hp : ∀ t : Times n, ∀ z ∈ cube (m + 1), theta ((Bar.Face.omitVertex k).map t i, z) = p)
    (hw : w ∈ domain n (m + 1)) : timeTop theta f r x k w = 0 := by
  have hd : fderiv ℝ (fun y : Times n × Times (m + 1) =>
      theta ((Bar.Face.omitVertex k).map y.1 i, y.2)) w = 0 :=
    fderiv_zero_on_box hw p (fun y hy => hp y.1 y.2 hy.2)
  unfold timeTop restrictedTop jetTop
  refine Finset.sum_eq_zero fun e _ => smul_eq_zero_of_right _ ?_
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨i, ?_⟩
  apply ContinuousAlternatingMap.map_coord_zero _ ⟨0, hq⟩
  simp only [affineSamples, ContinuousLinearMap.comp_apply, ← map_add, ← timeFace_affine]
  simp only [sampleTimeL_apply, sampleTime, timeFace]
  rw [hd]
  rfl

/-- Omitting the first vertex fixes the first time at one. -/
theorem timeTop_first_zero (hq : 0 < q 0) (hw : w ∈ domain n (m + 1)) :
    timeTop theta f r x 0 w = 0 := by
  refine timeTop_zero_of_constant f r x 0 0 hq 0 ?_ hw
  intro t z hz
  rw [Bar.Face.map_omitVertex, ite_eq_right (Fin.not_lt_zero _), Fin.cons_zero, theta_end hz]

/-- Omitting the last vertex fixes the last time at zero. -/
theorem timeTop_last_zero (hq : 0 < q (Fin.last n)) (hw : w ∈ domain n (m + 1)) :
    timeTop theta f r x (Fin.last (n + 1)) w = 0 := by
  refine timeTop_zero_of_constant f r x _ (Fin.last n) hq 1 ?_ hw
  intro t z hz
  rw [Bar.Face.map_omitVertex, ite_eq_left (Fin.castSucc_lt_last _), Fin.snoc_last, theta_start hz]

theorem integral_timeTop_first_zero (hq : 0 < q 0) :
    (∫ w, timeTop theta f r x 0 w ∂measure n (m + 1)) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hw => timeTop_first_zero f r x hq hw

theorem integral_timeTop_last_zero (hq : 0 < q (Fin.last n)) :
    (∫ w, timeTop theta f r x (Fin.last (n + 1)) w ∂measure n (m + 1)) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hw => timeTop_last_zero f r x hq hw

end GlobalResolutions.Kernel.TimeShuffle.Raw
