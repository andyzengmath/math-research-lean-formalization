module

public import GlobalResolutions.EndpointTrace
public import GlobalResolutions.WordDifferential

@[expose] public section

/-!
# Endpoint integrals and regularized limits

The two faces use the measure of the shorter word. Integrability
allows the constant vertex factor to pass through the integral
on the side occupied by the endpoint letter.
-/

open MeasureTheory Filter
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r : ℕ)

include hf hx

theorem integral_first :
    (∫ w, timeTop theta f r x 0 w ∂measure n (m + 1)) =
      vertexValue (f 0) x 0 * ∫ w,
        topValue (q := fun j : Fin n => q j.succ) (fun j => f j.succ) r x w
          ∂measure n (m + 1) := by
  have ht := integrable_topValue (q := fun j : Fin n => q j.succ)
    (f := fun j => f j.succ) (fun j => hf j.succ) hx r
  rw [← integral_const_mul_of_integrable ht]
  exact setIntegral_congr_fun ((measurable_ordered n).prod (measurable_cube (m + 1)))
    fun _ hw => trace_first f r x hw

theorem integral_last :
    (∫ w, timeTop theta f r x (Fin.last (n + 1)) w ∂measure n (m + 1)) =
      (∫ w, topValue (q := fun j : Fin n => q j.castSucc) (fun j => f j.castSucc) r x w
        ∂measure n (m + 1)) * vertexValue (f (Fin.last n)) x (Fin.last (m + 2)) := by
  have ht := integrable_topValue (q := fun j : Fin n => q j.castSucc)
    (f := fun j => f j.castSucc) (fun j => hf j.castSucc) hx r
  rw [← integral_mul_const_of_integrable ht]
  exact setIntegral_congr_fun ((measurable_ordered n).prod (measurable_cube (m + 1)))
    fun _ hw => trace_last f r x hw

variable [CompleteSpace A]

theorem tendsto_first :
    Tendsto (fun l => ∫ w, timeTop (smoothTheta l) f r x 0 w ∂measure n (m + 1)) atTop
      (𝓝 (vertexValue (f 0) x 0 * ∫ w,
        topValue (q := fun j : Fin n => q j.succ) (fun j => f j.succ) r x w
          ∂measure n (m + 1))) := by
  rw [← integral_first hf hx]
  exact tendsto_integral_timeTop hf hx r 0

theorem tendsto_last :
    Tendsto (fun l => ∫ w, timeTop (smoothTheta l) f r x (Fin.last (n + 1)) w
        ∂measure n (m + 1)) atTop
      (𝓝 ((∫ w, topValue (q := fun j : Fin n => q j.castSucc) (fun j => f j.castSucc) r x w
          ∂measure n (m + 1)) * vertexValue (f (Fin.last n)) x (Fin.last (m + 2)))) := by
  rw [← integral_last hf hx]
  exact tendsto_integral_timeTop hf hx r (Fin.last (n + 1))

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
