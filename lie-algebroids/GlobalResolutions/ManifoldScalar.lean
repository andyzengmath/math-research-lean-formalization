module

public import GlobalResolutions.ScalarFamilyManifold

@[expose] public section

/-!
# The scalar algebra on a parameter manifold

Sections are fields of slices which locally lie in the chart algebras.
Intersecting two parameter neighborhoods gives a common domain for sums
and products. Equality is equality of all restricted forms.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

open ScalarFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p : ℕ}

def chartHom (I : ModelWithCorners ℝ E H) (x : M) (V : Set E) (p : ℕ) :
    (∀ y : M, ScalarSlice.Space y p) →ₐ[ℝ]
      (∀ z : ↥((extChartAt I x).target ∩ V), ScalarSlice.Space z.val p) :=
  AlgHom.pi fun z : ↥((extChartAt I x).target ∩ V) =>
    (ScalarSlice.relabel ((extChartAt I x).symm z.val) z.val p).hom.comp
      (Pi.evalAlgHom ℝ (fun y : M => ScalarSlice.Space y p) ((extChartAt I x).symm z.val))

theorem chart_mono {x : M} {V W : Set E} {a : ∀ y : M, ScalarSlice.Space y p}
    (h : W ⊆ V) (ha : inChart I x V a ∈ subalgebra ((extChartAt I x).target ∩ V) p) :
    inChart I x W a ∈ subalgebra ((extChartAt I x).target ∩ W) p := by
  let S := (extChartAt I x).target
  let b : ScalarFamily.Space (S ∩ V) p := (⟨_, ha⟩ : ↥(subalgebra (S ∩ V) p))
  exact ((restrict (inter_subset_inter (Subset.rfl : S ⊆ S) h) p).hom b : ↥(subalgebra (S ∩ W) p)).property

theorem common_chart {a b : ∀ y : M, ScalarSlice.Space y p}
    (ha : LocallySmooth I a) (hb : LocallySmooth I b) (x : M) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
      chartHom I x V p a ∈ subalgebra ((extChartAt I x).target ∩ V) p ∧
      chartHom I x V p b ∈ subalgebra ((extChartAt I x).target ∩ V) p := by
  obtain ⟨V, ho, hx, hv⟩ := ha x
  obtain ⟨W, ho', hx', hw⟩ := hb x
  exact ⟨V ∩ W, ho.inter ho', ⟨hx, hx'⟩,
    chart_mono inter_subset_left hv, chart_mono inter_subset_right hw⟩

def algebra (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) : Subalgebra ℝ (∀ y : M, ScalarSlice.Space y p) where
  carrier := {a | LocallySmooth I a}
  zero_mem' x := by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    change chartHom I x univ p 0 ∈ _
    rw [map_zero]
    exact zero_mem _
  add_mem' := by
    intro a b ha hb x
    obtain ⟨V, ho, hx, hv, hw⟩ := common_chart ha hb x
    refine ⟨V, ho, hx, ?_⟩
    change chartHom I x V p (a + b) ∈ _
    rw [map_add]
    exact add_mem hv hw
  one_mem' x := by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    change chartHom I x univ p 1 ∈ _
    rw [map_one]
    exact one_mem _
  mul_mem' := by
    intro a b ha hb x
    obtain ⟨V, ho, hx, hv, hw⟩ := common_chart ha hb x
    refine ⟨V, ho, hx, ?_⟩
    change chartHom I x V p (a * b) ∈ _
    rw [map_mul]
    exact mul_mem hv hw
  algebraMap_mem' c x := by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    change chartHom I x univ p (algebraMap ℝ _ c) ∈ _
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c

def Space (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (p : ℕ) := ↥(algebra I M p)

instance instRing : Ring (Space I M p) := inferInstanceAs (Ring ↥(algebra I M p))

instance instAlgebra : Algebra ℝ (Space I M p) := inferInstanceAs (Algebra ℝ ↥(algebra I M p))

def atParam (I : ModelWithCorners ℝ E H) (x : M) (p : ℕ) :
    Space I M p →ₐ[ℝ] ScalarSlice.Space x p :=
  (Pi.evalAlgHom ℝ (fun y : M => ScalarSlice.Space y p) x).comp (algebra I M p).val

@[ext]
theorem ext {a b : Space I M p} (h : ∀ x, atParam I x p a = atParam I x p b) : a = b :=
  Subtype.ext (funext h)

variable {U V : Forms M ℝ p}

def ofForm (hu : ∀ x, ChartSmoothAt I U x) : Space I M p :=
  (⟨_, (locallySmooth_iff I (fun x => ScalarSlice.ofForm (hu x).slice)).mpr
    ⟨U, hu, fun _ => rfl⟩⟩ : ↥(algebra I M p))

theorem atParam_ofForm (hu : ∀ x, ChartSmoothAt I U x) (x : M) :
    atParam I x p (ofForm hu) = ScalarSlice.ofForm (hu x).slice := rfl

theorem exists_rep (a : Space I M p) :
    ∃ (U : Forms M ℝ p) (hu : ∀ x, ChartSmoothAt I U x), ofForm hu = a := by
  obtain ⟨U, hu, he⟩ :=
    (locallySmooth_iff I _).mp (a : ↥(algebra I M p)).property
  exact ⟨U, hu, ext he⟩

theorem ofForm_eq_iff (hu : ∀ x, ChartSmoothAt I U x) (hv : ∀ x, ChartSmoothAt I V x) :
    ofForm hu = ofForm hv ↔ ∀ x, Projected.EqOnSlice x U V :=
  ⟨fun h x => (ScalarSlice.ofForm_eq_iff (hu x).slice (hv x).slice).mp
    (congrArg (atParam I x p) h),
   fun h => ext fun x => (ScalarSlice.ofForm_eq_iff (hu x).slice (hv x).slice).mpr (h x)⟩

end GlobalResolutions.Kernel.Bar.ManifoldScalar
