module

public import GlobalResolutions.FiberSmooth

@[expose] public section

/-!
# Gluing fiber forms on a parameter manifold

An inherited chart on an open subset has the same coordinate map as
the ambient chart. Its extended target is open relative to the range
of the model with corners.
-/

open Set TopologicalSpace
open GlobalResolutions.Kernel.Bar
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]

/-- The inclusion of an open submanifold has the identity as a chart extension. -/
theorem ManifoldParameter.openInclusion (J : ModelWithCorners ℝ D K) (U : Opens M) :
    ManifoldParameter J J (Subtype.val : U → M) :=
  ⟨continuous_subtypeVal, fun y =>
    ⟨univ, _root_.id, isOpen_univ, mem_univ _, contDiffOn_id,
      fun _ hz => (extChartAt J y).right_inv hz.1⟩⟩

end GlobalResolutions.Kernel.Bar

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A G : Type*} [CommRing A] [AddCommGroup G] [Module A G] {p k : ℕ}
    {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ D K} {χ : M → ↥(ordered p) → A →+* ℝ}

/-- Restrict a field to an open submanifold of the parameter space. -/
def restrictOpen (W : Opens M) (b : FiberForm χ G (Times p) k) :
    FiberForm (fun y : W => χ y.val) G (Times p) k :=
  fun y => b y.val

theorem SmoothIn.restrictOpen {b : FiberForm χ G (Times p) k} (hb : SmoothIn J b)
    (W : Opens M) : SmoothIn J (restrictOpen W b) := by
  intro l
  obtain ⟨F, hs, he⟩ := hb l
  exact ⟨_, hs.change (ManifoldParameter.openInclusion J W), fun y t v => he y.val t v⟩

variable {ι : Type*}

/-- Locality in the inherited charts, including at parameter corners. -/
theorem smoothIn_iff_restrictOpen (J : ModelWithCorners ℝ D K) (b : FiberForm χ G (Times p) k)
    (W : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ W i) :
    SmoothIn J b ↔ ∀ i, SmoothIn J (restrictOpen (W i) b) := by
  refine ⟨fun h i => h.restrictOpen (W i), ?_⟩
  intro h
  refine (smoothIn_iff_chart J b).mpr fun l x => ?_
  obtain ⟨i, hi⟩ := hc x
  let y : W i := ⟨x, hi⟩
  obtain ⟨V, ho, hy, F, hs, he⟩ := (smoothIn_iff_chart J _).mp (h i) l y
  let R := J.symm ⁻¹' (chartAt K y).target
  have hR : IsOpen R := (chartAt K y).open_target.preimage J.continuous_symm
  have hr : extChartAt J x x ∈ R := by
    have hm := mem_extChartAt_target (I := J) y
    rw [extChartAt_target] at hm
    exact hm.1
  have sub : (extChartAt J x).target ∩ (R ∩ V) ⊆ (extChartAt J y).target ∩ V := by
    rw [extChartAt_target, extChartAt_target]
    exact fun _ hz => ⟨⟨hz.2.1, hz.1.2⟩, hz.2.2⟩
  refine ⟨R ∩ V, hR.inter ho, ⟨hr, hy⟩, _, hs.change (SmoothParameter.restrict sub), ?_⟩
  intro z t v
  have eq : ((extChartAt J y).symm z.val).val = (extChartAt J x).symm z.val :=
    (chartAt K x).subtypeRestr_symm_apply (U := W i) ⟨y⟩ (y := J.symm z.val) z.property.2.1
  exact (he ⟨z.val, sub z.property⟩ t v).trans (congrArg (fun u => contract b l u t v) eq)

/-- Compatible smooth fields on arbitrary parameter opens glue uniquely. -/
theorem gluingOpen (J : ModelWithCorners ℝ D K) (χ : M → ↥(ordered p) → A →+* ℝ)
    (W : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ W i)
    (a : ∀ i, FiberForm (fun y : W i => χ y.val) G (Times p) k)
    (hs : ∀ i, SmoothIn J (a i))
    (he : ∀ i j (x : M) (hi : x ∈ W i) (hj : x ∈ W j), a i ⟨x, hi⟩ = a j ⟨x, hj⟩) :
    ∃! b : FiberForm χ G (Times p) k, SmoothIn J b ∧ ∀ i, restrictOpen (W i) b = a i := by
  choose index hm using fun x => hc x
  let b : FiberForm χ G (Times p) k := fun x => a (index x) ⟨x, hm x⟩
  have agree (i : ι) : restrictOpen (W i) b = a i := by
    funext y
    exact he (index y.val) i y.val (hm y.val) y.property
  have hb : SmoothIn J b := by
    refine (smoothIn_iff_restrictOpen J b W hc).mpr fun i => ?_
    rw [agree i]
    exact hs i
  refine ⟨b, ⟨hb, agree⟩, fun c h => ?_⟩
  funext x
  exact congrFun (h.2 (index x)) ⟨x, hm x⟩

end GlobalResolutions.Kernel.CE.FiberForm
