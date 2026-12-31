module

public import GlobalResolutions.IgusaWordLimit

@[expose] public section

/-!
# Restricting the shuffle coefficient to an affine parameter space

Each slot sees its own time and the shared heights. Differentiating
after the substitution retains the tangents along a crease of the
clipped path. For smooth paths the chain rule moves the linear part
of the substitution to the argument vectors.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {N d m : ℕ} {q : Fin N → ℕ}

/-- Sample each slot after a common affine substitution in the time and height variables. -/
def restrictedTop (p : ℝ × Times d → Times (d + 1)) (f : ∀ i, Coefficient E A d (q i))
    (r : ℕ) (x : E) (v : Fin N ⊕ Fin m → V) (b : Times N × Times d)
    (L : V →L[ℝ] (Times N × Times d)) (w : V) : A :=
  jetTop f r x v (affineSamples p (fun i => sampleTimeL d i b)
    (fun i => (sampleTimeL d i).comp L) w)

/-- For smooth paths the restricted coefficient acts on the images of the directions. -/
theorem restrictedTop_smooth (n : ℕ) (f : ∀ i, Coefficient E A d (q i))
    (r : ℕ) (x : E) (v : Fin N ⊕ Fin m → V) (b : Times N × Times d)
    (L : V →L[ℝ] (Times N × Times d)) (w : V) :
    restrictedTop (smoothTheta n) f r x v b L w =
      jetTop f r x (L ∘ v) (affineSamples (smoothTheta n) (fun _ => 0) (sampleTimeL d)
        (b + L w)) := by
  simp only [restrictedTop, jetTop, orderedProduct, affineSamples, smoothTheta_affine_fderiv]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, zero_add, map_add]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A d (q i)} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure V}
    [μ.IsAddHaarMeasure] {K : Set V} (r : ℕ) (v : Fin N ⊕ Fin m → V)
    (b : Times N × Times d) (L : V →L[ℝ] (Times N × Times d))
    (hK : IsCompact K) (hz : ∀ w ∈ K, (b + L w).2 ∈ cube d)

include hf hx hK hz

theorem integrableOn_restrictedTop :
    (∀ n, IntegrableOn (restrictedTop (smoothTheta n) f r x v b L) K μ) ∧
      IntegrableOn (restrictedTop theta f r x v b L) K μ :=
  integrableOn_jetTop hf hx r v (fun i => sampleTimeL d i b)
    (fun i => (sampleTimeL d i).comp L) hK (fun w hw _ => hz w hw)

/-- Convergence to the coefficient formed with derivatives on the parameter space. -/
theorem tendsto_integral_restrictedTop [CompleteSpace A] :
    Tendsto (fun n => ∫ w in K, restrictedTop (smoothTheta n) f r x v b L w ∂μ)
      atTop (𝓝 (∫ w in K, restrictedTop theta f r x v b L w ∂μ)) :=
  tendsto_integral_jetTop hf hx r v (fun i => sampleTimeL d i b)
    (fun i => (sampleTimeL d i).comp L) hK (fun w hw _ => hz w hw)

end GlobalResolutions.Kernel.TimeShuffle.Raw
