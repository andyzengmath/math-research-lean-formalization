module

public import GlobalResolutions.ScalarEdgeFactor
public import GlobalResolutions.SignedWordFunction
public import GlobalResolutions.BarEdgeKernel

@[expose] public section

/-!
# The signed word integral on an edge

When every letter has degree one the time reversal cancels the
word sign. This includes the empty word. A letter of any other
degree forces both expressions to vanish.
-/

open MeasureTheory

namespace GlobalResolutions.Kernel.Bar.Edge

/-- A zero slot annihilates the entire ordered product. -/
theorem integral_zero_of_mem {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {w : List (ℝ → A)} (h : (0 : ℝ → A) ∈ w) : integral w = 0 := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
  apply List.prod_eq_zero
  exact List.mem_ofFn.mpr ⟨i, congrFun hi (t i)⟩

end GlobalResolutions.Kernel.Bar.Edge

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {N : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ}

/-- A nonzero word on the edge consists entirely of one-forms. -/
theorem degree_one_of_ne_zero {f : ∀ i, Coefficient E A 0 (q i)} {x : E}
    (h : wordIntegral f x ≠ 0) (i : Fin N) : q i = 1 := by
  have hp (j : Fin N) : 0 ≤ (q j : ℤ) - 1 := by
    have hz : q j ≠ 0 := fun hq => h (wordIntegral_zero_of_function f x j hq)
    omega
  have hs : ∑ j, ((q j : ℤ) - 1) = 0 := wordIntegral_degree h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hs i (Finset.mem_univ i)
  omega

private theorem time_integral (F : Times N → A) :
    (∫ w, F w.1 ∂measure N 0) = ∫ t in ordered N, F t := by
  rw [measure, domain, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst,
    measureReal_def, Measure.restrict_apply_univ, cube_volume, ENNReal.toReal_one, one_smul]

private theorem all_one (f : Fin N → Coefficient E A 0 1) (x : E) :
    wordIntegral (q := fun _ => 1) f x =
      Bar.Edge.integral (List.ofFn (factors (q := fun _ => 1) f x)) := by
  let c : Fin N → Kernel.Coefficient E A 0 0 := f
  have hs : wordExponent (fun _ : Fin N => 1) = (chenExponent (fun _ : Fin N => 0) : ℤ) :=
    wordExponent_succ _
  rw [wordIntegral, hs, zpow_natCast, ← integral_smul, Bar.Edge.integral_ofFn, ← time_integral]
  refine integral_congr_ae ?_
  filter_upwards [topValue_edge_ae c id] with t ht
  refine Eq.trans ?_ ((topValue_succ (r := fun _ => 0) c id _ x t).trans (ht x))
  simp only [topValue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : Increasing e <;> simp [shuffleWeight, h, pow_add, mul_smul, c]

/-- The ordered edge integral with one positive-tangent factor per slot. -/
theorem wordIntegral_eq (f : ∀ i, Coefficient E A 0 (q i)) (x : E) :
    wordIntegral f x = Bar.Edge.integral (List.ofFn (factors f x)) := by
  by_cases hq : ∀ i, q i = 1
  · have he : q = fun _ => 1 := funext hq
    subst q
    exact all_one f x
  obtain ⟨i, hi⟩ := not_forall.mp hq
  have hz : wordIntegral f x = 0 := by
    by_contra h
    exact hi (degree_one_of_ne_zero h i)
  rw [hz]
  symm
  apply Bar.Edge.integral_zero_of_mem
  exact List.mem_ofFn.mpr ⟨i, funext fun _ => ite_eq_right hi⟩

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
