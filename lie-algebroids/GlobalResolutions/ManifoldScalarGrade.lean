module

public import GlobalResolutions.ManifoldScalar

@[expose] public section

/-!
# The grading on global scalar forms

A degree component of a smooth representative has the same chart
neighborhoods as the original form. Its restrictions therefore give
a global homogeneous section.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p : ℕ} {U : Forms M ℝ p} {i : ℤ}

def part (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) (i : ℤ) : Submodule ℝ (Space I M p) where
  carrier := {a | ∀ x, atParam I x p a ∈ ScalarSlice.part x p i}
  zero_mem' x := (ScalarSlice.part x p i).zero_mem
  add_mem' ha hb x := (ScalarSlice.part x p i).add_mem (ha x) (hb x)
  smul_mem' c _ ha x := (ScalarSlice.part x p i).smul_mem c (ha x)

theorem ofForm_mem (hu : ∀ x, ChartSmoothAt I U x) :
    ofForm hu ∈ part I M p i ↔ ∀ x, ScalarSlice.PureAt x i U :=
  ⟨fun h x => (ScalarSlice.ofForm_mem (hu x).slice).mp (h x),
    fun h x => (ScalarSlice.ofForm_mem (hu x).slice).mpr (h x)⟩

theorem chart_isolate (hu : ∀ x, ChartSmoothAt I U x) (a : ℕ) :
    ∀ x, ChartSmoothAt I (isolate U a) x := by
  intro x
  obtain ⟨V, ho, hx, hv⟩ := hu x
  refine ⟨V, ho, hx, ?_⟩
  have he : changeParameter (extChartAt I x).symm (isolate U a) =
      isolate (changeParameter (extChartAt I x).symm U) a := by
    funext k z
    by_cases h : k.val = a <;> simp [changeParameter, isolate, h]
  rw [he]
  exact hv.isolate a

theorem isolate_mem (hu : ∀ x, ChartSmoothAt I U x) (a : ℕ) :
    ofForm (chart_isolate hu a) ∈ part I M p a :=
  fun x => ScalarSlice.isolate_mem (hu x).slice a

theorem sum_isolate (hu : ∀ x, ChartSmoothAt I U x) :
    ∑ a : Fin (p + 1), ofForm (chart_isolate hu a.val) = ofForm hu := by
  apply ext
  intro x
  rw [map_sum]
  exact ScalarSlice.sum_isolate (hu x).slice

theorem internal (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) : DirectSum.IsInternal (part I M p) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    refine Submodule.disjoint_def.mpr fun a ha ho => ext fun x => ?_
    rw [map_zero]
    have hle : (⨆ j, ⨆ (_ : j ≠ i), part I M p j) ≤
        (⨆ j, ⨆ (_ : j ≠ i), ScalarSlice.part x p j).comap (atParam I x p).toLinearMap := by
      refine iSup₂_le fun j hj b hb => ?_
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hb x))
    exact Submodule.disjoint_def.mp
      ((ScalarSlice.internal x p).submodule_iSupIndep i) _ (ha x) (hle ho)
  · apply Submodule.eq_top_iff'.mpr
    intro a
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    rw [← sum_isolate hu]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.mem_iSup_of_mem (b.val : ℤ) (isolate_mem hu b.val)

def ringGrade (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) : Balanced.RingGrade (Space I M p) where
  grade := ⟨part I M p, (internal I M p).chooseDecomposition⟩
  one_mem x := ScalarSlice.one_mem x p
  mul_mem ha hb x := ScalarSlice.mul_mem (ha x) (hb x)

theorem gradedComm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) : (ringGrade I M p).GradedComm := by
  intro i j a b ha hb
  apply ext
  intro x
  rw [map_zsmul, map_mul, map_mul]
  exact ScalarSlice.gradedComm x p (ha x) (hb x)

def slice (I : ModelWithCorners ℝ E H) (x : M) (p : ℕ) :
    Balanced.ScalarMap (ringGrade I M p) (ScalarSlice.ringGrade x p) where
  hom := atParam I x p
  preserves ha := ha x

end GlobalResolutions.Kernel.Bar.ManifoldScalar
