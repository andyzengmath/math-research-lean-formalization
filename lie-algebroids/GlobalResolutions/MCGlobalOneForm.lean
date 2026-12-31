module

public import GlobalResolutions.MCGlobalValues

@[expose] public section

/-!
# Relative one-forms over a parameter manifold

Only the coefficients depend on the parameter. The differentials
of the simplex coordinates provide a global system of covectors.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

open ProjectiveFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H} {p : ℕ}

theorem oneValue_mul {a : Space J M p} (ha : a ∈ part J M p 0) (b : Space J M p)
    (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (a * b) = (point J x t).hom a * oneValue J x t v b :=
  ScalarSlice.oneValue_mul (ha x) (atParam J x p b) t v

theorem function_mem {u : M × Times p → ℝ} (hu : ∀ x, ChartSmoothAt J (asForm u) x) :
    ofForm hu ∈ part J M p 0 := by
  rw [ofForm_mem]
  intro x k hk
  exact asForm_zeroFormAt u x k (by rintro rfl; simp at hk)

/-- A family of linear maps with jointly smooth coefficients in the chosen charts. -/
def ofLinear (J : ModelWithCorners ℝ E H) {w : M × Times p → Times p →ₗ[ℝ] ℝ}
    (hw : ∀ (v : Times p) (x : M), ChartSmoothAt J (asForm (fun z => w z v)) x) :
    Space J M p :=
  let hcoord (i : Fin p) (x : M) :
      ChartSmoothAt J (asForm (fun z : M × Times p => z.2 i)) x := by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    rw [changeParameter_asForm]
    exact smoothForms_asForm ⟨univ, fun z => z.2 i, isOpen_univ, subset_univ _,
      ((ContinuousLinearMap.proj i : Times p →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn,
      fun _ _ => rfl⟩
  ∑ i : Fin p, ofForm (hw (Pi.single i 1)) * d J M p (ofForm (hcoord i))

variable {w : M × Times p → Times p →ₗ[ℝ] ℝ}
    (hw : ∀ (v : Times p) (x : M), ChartSmoothAt J (asForm (fun z => w z v)) x)

theorem ofLinear_mem : ofLinear J hw ∈ part J M p 1 := by
  dsimp only [ofLinear]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact (ringGrade J M p).mul_mem (function_mem _) ((dg J M p).degree (function_mem _))

theorem oneValue_ofLinear (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (ofLinear J hw) = w (x, t.val) v := by
  dsimp only [ofLinear]
  rw [map_sum]
  calc
    _ = ∑ i : Fin p, v i • w (x, t.val) (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [oneValue_mul (function_mem _)]
      erw [oneValue_d_ofForm (u := fun z : M × Times p => z.2 i), point_ofForm]
      let L : Times p →L[ℝ] ℝ := ContinuousLinearMap.proj i
      change w (x, t.val) _ * fderivWithin ℝ L (ordered p) t.val v = _
      rw [L.fderivWithin (uniqueDiffOn_ordered p _ t.property), smul_eq_mul, mul_comm]
      rfl
    _ = w (x, t.val) v := by
      simp_rw [← map_smul, ← map_sum]
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

end GlobalResolutions.Kernel.Bar.ManifoldScalar
