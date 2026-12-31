module

public import GlobalResolutions.ManifoldScalarGrade

@[expose] public section

/-!
# Multiplication and relative differentiation in charts

The signed product and relative differential commute with precomposition
by the inverse chart. Their formulas on global representatives can
therefore be checked on each slice.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p : ℕ} {U V : Forms M ℝ p}

theorem chart_product (hu : ∀ x, ChartSmoothAt I U x) (hv : ∀ x, ChartSmoothAt I V x)
    (i : ℤ) : ∀ x, ChartSmoothAt I (product i U V) x := by
  intro x
  obtain ⟨W, ho, hx, hw⟩ := hu x
  obtain ⟨D, ho', hx', hd⟩ := hv x
  let S := (extChartAt I x).target
  have hW : S ∩ (W ∩ D) ⊆ S ∩ W := fun _ h => ⟨h.1, h.2.1⟩
  have hD : S ∩ (W ∩ D) ⊆ S ∩ D := fun _ h => ⟨h.1, h.2.2⟩
  refine ⟨W ∩ D, ho.inter ho', ⟨hx, hx'⟩, ?_⟩
  rw [← changeParameter_product]
  exact (hw.changeParameter (SmoothParameter.restrict hW)).product
    (hd.changeParameter (SmoothParameter.restrict hD)) i

theorem mul_ofForm {i : ℤ} (hu : ∀ x, ChartSmoothAt I U x) (hv : ∀ x, ChartSmoothAt I V x)
    (hi : ∀ x, ScalarSlice.PureAt x i U) :
    ofForm hu * ofForm hv = ofForm (chart_product hu hv i) :=
  ext fun x => ScalarSlice.mul_ofForm (hu x).slice (hv x).slice (hi x)

theorem mul_sum (hu : ∀ x, ChartSmoothAt I U x) (hv : ∀ x, ChartSmoothAt I V x) :
    ofForm hu * ofForm hv =
      ∑ a : Fin (p + 1), ofForm (chart_product (chart_isolate hu a.val) hv a.val) := by
  apply ext
  intro x
  rw [map_sum, map_mul]
  exact ScalarSlice.mul_sum (hu x).slice (hv x).slice

theorem chart_differential (hu : ∀ x, ChartSmoothAt I U x) :
    ∀ x, ChartSmoothAt I (differential U) x := by
  intro x
  obtain ⟨W, ho, hx, hw⟩ := hu x
  refine ⟨W, ho, hx, ?_⟩
  rw [← changeParameter_differential]
  exact hw.differential

theorem d_mem_algebra (a : Space I M p) :
    (fun x => ScalarSlice.d x p (atParam I x p a)) ∈ algebra I M p := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  exact (ScalarFamily.locallySmooth_iff I _).mpr ⟨_, chart_differential hu,
    fun x => (ScalarSlice.d_ofForm (hu x).slice).symm⟩

def d (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) : Space I M p →ₗ[ℝ] Space I M p where
  toFun a := (⟨_, d_mem_algebra a⟩ : ↥(algebra I M p))
  map_add' a b := ext fun x =>
    map_add (ScalarSlice.d x p) (atParam I x p a) (atParam I x p b)
  map_smul' c a := ext fun x => map_smul (ScalarSlice.d x p) c (atParam I x p a)

theorem d_ofForm (hu : ∀ x, ChartSmoothAt I U x) :
    d I M p (ofForm hu) = ofForm (chart_differential hu) :=
  ext fun x => ScalarSlice.d_ofForm (hu x).slice

def dg (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) : Balanced.Differential (ringGrade I M p) where
  toLinearMap := d I M p
  degree ha x := ScalarSlice.d_mem (ha x)
  square a := ext fun x => ScalarSlice.d_square (atParam I x p a)
  leibniz := by
    intro i a ha b
    apply ext
    intro x
    rw [map_add, map_zsmul]
    exact ScalarSlice.d_leibniz (ha x) (atParam I x p b)

theorem slice_commutes (I : ModelWithCorners ℝ E H) (x : M) (p : ℕ) :
    (slice I x p).Commutes (dg I M p) (ScalarSlice.dg x p) := fun _ => rfl

theorem d_dimension_zero (a : Space I M 0) : d I M 0 a = 0 :=
  ext fun x => ScalarSlice.d_dimension_zero (atParam I x 0 a)

end GlobalResolutions.Kernel.Bar.ManifoldScalar
