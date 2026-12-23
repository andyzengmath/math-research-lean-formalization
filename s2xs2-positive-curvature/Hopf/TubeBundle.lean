import Hopf.TubeCoefficients

/-!
# Leading terms on the normal bundle
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}
  {a b k : Scalar E} {s : Section E} {r d : ℝ}

namespace Minimizer

variable [FiniteDimensional ℝ V]

theorem component_response (h : Minimizer A r d s) (c : BundleChart B V E) (a : Scalar E)
    (y : B) :
    response (fun w ↦ c.value F ((y,0),w)) (fun w ↦ c.scalar a (y,w)) =
      c.components (displacement F a) y := by
  let z := c.base.symm y
  let e := c.frame z
  let := FiniteDimensional.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective
  exact response_isometry e (h.initial_smooth z) (A.positive z) (a z)

theorem component_coefficient (h : Minimizer A r d s) (c : BundleChart B V E)
    (a k : Scalar E) (y : B) :
    coefficient (fun w ↦ c.value F ((y,0),w)) (fun w ↦ c.scalar a (y,w)) (c.scalar k (y,0)) =
      fourth F a k (c.base.symm y) := by
  let z := c.base.symm y
  let e := c.frame z
  let := FiniteDimensional.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective
  have he : c.scalar k (y,0) = k z 0 := by simp [BundleChart.scalar,z]
  rw [he]
  exact coefficient_isometry e (h.initial_smooth z) (A.positive z) (a z) (k z 0)

/-- Use the same section in every local trivialization, with the inverse Hessian
and covector computed in the actual fiber. -/
theorem chart_factors (h : Minimizer A r d s) (ht : TaylorData A a b k)
    (hc : c ∈ A.charts) {x : B} (hx : x ∈ c.base.target) :
    Leading (c.motion s) 2 (c.components (displacement F a)) x ∧
      Leading (c.minimum F s) 4 (fourth F a k ∘ c.base.symm) x := by
  have e₁ := funext (h.component_response c a)
  have e₂ := funext (h.component_coefficient c a k)
  have e₃ : c.minimum F s = fun p ↦ c.value F (p,c.motion s p) :=
    funext fun p ↦ (c.value_motion F s p).symm
  change _ ∧ Leading _ 4 (fun y ↦ fourth F a k (c.base.symm y)) x
  rw [← e₁, ← e₂, e₃]
  have he : ∀ᶠ p : B × ℝ in 𝓝 (x,0), p.1 ∈ c.base.target ∧ |p.2| < d := by
    have hd : |(0 : ℝ)| < d := by simpa using h.time
    exact ((continuous_fst.tendsto (x,(0 : ℝ))).eventually
      (c.base.open_target.eventually_mem hx)).and
      ((continuous_snd.abs.tendsto (x,(0 : ℝ))).eventually (Iio_mem_nhds hd))
  apply local_reduction (TubeData.smooth_near hc hx) (ht.chart_expansion hc hx)
  · filter_upwards [c.base.open_target.eventually_mem hx] with y hy
    refine ⟨?_,(TubeData.chart_min hc hy).fderiv_eq_zero,TubeData.chart_pos hc hy,?_,?_⟩
    · simp [BundleChart.value,A.zero]
    · simp [BundleChart.scalar,ht.second]
    · simp [BundleChart.scalar,ht.third]
  · exact he.mono fun p e ↦ h.smooth c hc _ e.1 _ e.2
  · exact Eventually.of_forall fun y ↦ by simp [BundleChart.motion,h.center]
  · exact he.mono fun _ e ↦ (h.chart_root c e.2).2

end Minimizer

end Hopf.Tube
