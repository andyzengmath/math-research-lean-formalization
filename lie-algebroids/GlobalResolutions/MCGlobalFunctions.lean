module

public import GlobalResolutions.MCChartJoint
public import GlobalResolutions.MCGlobalOneForm
public import GlobalResolutions.MCFunctionValues
public import GlobalResolutions.ScalarFamilyFunctions

@[expose] public section

/-!
# Smooth base functions over parameter manifolds
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

open ManifoldScalar ProjectiveFrame

variable {D K M F H N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ D K} {I : ModelWithCorners ℝ F H}
    {p q : ℕ} {σ : M → ↥(ordered p) → N}

/-- A scalar representative only has to agree on the closed simplex. -/
theorem chart_function {u : M × Times p → ℝ}
    (hu : ChartJoint J 𝓘(ℝ, ℝ) (fun x (t : ordered p) => u (x, t.val))) (x : M) :
    ChartSmoothAt J (asForm u) x := by
  obtain ⟨V, ho, hx, h⟩ := hu x
  refine ⟨V, ho, hx, ?_⟩
  rw [changeParameter_asForm, ScalarFamily.smooth_asForm_iff]
  refine ⟨mapsTo_univ _ _, ?_⟩
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  obtain ⟨W, g, hW, hm, hg, he⟩ := h ⟨y, hy⟩ ⟨t, ht⟩
  exact ⟨W, g, hW, hm, contMDiffOn_iff_contDiffOn.mp hg, fun z hz =>
    he ⟨z.1, hz.1.1⟩ ⟨z.2, hz.1.2⟩ hz.2⟩

theorem ChartJoint.function (hσ : ChartJoint J I σ) (f : C^∞⟮I, N; ℝ⟯) (x : M) :
    ChartSmoothAt J (asForm (fun z : M × Times p => f (onTimes (σ z.1) z.2))) x := by
  apply chart_function
  simp only [onTimes_apply]
  exact hσ.comp f.contMDiff

variable (hσ : ChartJoint J I σ)

/-- Geometric evaluation of functions over the entire parameter manifold. -/
def globalFunctions : Balanced.ScalarMap
    (Balanced.RingGrade.base C^∞⟮I, N; ℝ⟯) (ringGrade J M p) :=
  fromValues (point J) ext_zero σ (fun f => ofForm (hσ.function f))
    (fun f => function_mem (hσ.function f))
    (fun f x t => congrArg f (onTimes_apply (σ x) t))

theorem globalFunctions_apply (f : C^∞⟮I, N; ℝ⟯) :
    (globalFunctions hσ).hom f = ofForm (hσ.function f) := rfl

theorem point_globalFunctions (f : C^∞⟮I, N; ℝ⟯) (x : M) (t : ordered p) :
    (point J x t).hom ((globalFunctions hσ).hom f) = f (σ x t) :=
  congrArg f (onTimes_apply (σ x) t)

theorem d_globalFunctions (f : C^∞⟮I, N; ℝ⟯) (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (d J M p ((globalFunctions hσ).hom f)) =
      mfderiv I 𝓘(ℝ, ℝ) f (σ x t) (velocity I (σ x) t v) := by
  rw [globalFunctions_apply, oneValue_d_ofForm]
  exact fderivWithin_apply_velocity (hσ.slice x) f
    (fun s => congrArg f (onTimes_apply (σ x) s)) t v

theorem globalFunctions_change {D' K' M' : Type*} [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [TopologicalSpace K'] [TopologicalSpace M'] [ChartedSpace K' M']
    {J' : ModelWithCorners ℝ D' K'} {φ : M' → M} (hφ : ManifoldParameter J' J φ) :
    globalFunctions (hσ.change hφ) = (change hφ p).comp (globalFunctions hσ) := by
  refine map_ext (point J') ext_zero fun f y t => ?_
  exact (point_globalFunctions (hσ.change hφ) f y t).trans
    ((point_change hφ y t _).trans (point_globalFunctions hσ f _ _)).symm

theorem globalFunctions_pullback (τ : SimplexMap p q) :
    globalFunctions (hσ.simplex τ) = (pullback τ J M).comp (globalFunctions hσ) := by
  refine map_ext (point J) ext_zero fun f x t => ?_
  exact (point_globalFunctions (hσ.simplex τ) f x t).trans
    ((point_pullback τ x t _).trans (point_globalFunctions hσ f _ _)).symm

end GlobalResolutions.Kernel.Bar.MCFunctions
