module

public import GlobalResolutions.CollisionSamples
public import GlobalResolutions.CollisionShuffle
public import GlobalResolutions.WordDifferential

@[expose] public section

/-!
# The integral on a collision face

The two factors have the same restricted path and the same derivative
on the face source. The face and the merged word use the same measure.
-/

open Set MeasureTheory Filter GlobalResolutions.Kernel.Stokes
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ j, Coefficient E A (m + 1) (q j))

/-- A collision substitutes the same time before forming either sample jet. -/
theorem timeTop_merge (p : ℝ × Times (m + 1) → Times (m + 2))
    (r : ℕ) (x : E) (i : Fin n) :
    timeTop p f r x i.castSucc.succ = pathTop p (mergedWord f i) r x := by
  funext w
  rw [timeTop, restrictedTop, pathTop, ← jetTop_merge]
  have hv : timeAxes n m ∘ finSumFinEquiv = direction ∘ faceAxis n m :=
    funext faceAxis_direction
  rw [hv, funext (dup_jet p i w)]
  rfl

/-- The identity holds pointwise on the original clipped face. -/
theorem timeTop_theta_merge (r : ℕ) (x : E) (i : Fin n) :
    timeTop theta f r x i.castSucc.succ = topValue (mergedWord f i) r x :=
  (timeTop_merge f theta r x i).trans (pathTop_theta _ _ _)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E} {f}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) (r : ℕ)

include hf hx

theorem integrable_collision_merge (i : Fin n) :
    Integrable (timeTop theta f r x i.castSucc.succ) (measure n (m + 1)) ∧
    Integrable (topValue (mergedWord f i) r x) (measure n (m + 1)) :=
  ⟨(integrable_timeTop hf hx r _).2, integrable_topValue (smoothForm_mergedWord hf i) hx r⟩

variable [CompleteSpace A]

/-- The regularized collision integrals have the merged word as their limit. -/
theorem tendsto_collision_merge (i : Fin n) :
    Tendsto (fun l => ∫ w, timeTop (smoothTheta l) f r x i.castSucc.succ w
        ∂measure n (m + 1)) atTop
      (𝓝 (∫ w, topValue (mergedWord f i) r x w ∂measure n (m + 1))) := by
  simp only [timeTop_merge]
  exact tendsto_integral_pathTop (smoothForm_mergedWord hf i) hx r

theorem integral_timeTop_merge (i : Fin n) :
    (∫ w, timeTop theta f r x i.castSucc.succ w ∂measure n (m + 1)) =
      ∫ w, topValue (mergedWord f i) r x w ∂measure n (m + 1) :=
  tendsto_nhds_unique (tendsto_integral_timeTop hf hx r _) (tendsto_collision_merge hf hx r i)

end GlobalResolutions.Kernel.TimeShuffle.Raw
