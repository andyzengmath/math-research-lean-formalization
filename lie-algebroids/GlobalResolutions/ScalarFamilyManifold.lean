module

public import GlobalResolutions.ScalarFamilyCharts
public import GlobalResolutions.ScalarFamilyGluing

@[expose] public section

/-!
# A chart criterion for global families of slices

A field of slices over a manifold comes from one relative form if and only
if its chart expressions locally belong to the family algebras. The proof
constructs a representative from the prescribed slices. Its joint smoothness
follows from the chart criterion, independently of the representatives
chosen away from the closed simplex.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p : ℕ}

def inChart (I : ModelWithCorners ℝ E H) (x : M) (V : Set E)
    (a : ∀ y : M, ScalarSlice.Space y p) (z : ↥((extChartAt I x).target ∩ V)) :
    ScalarSlice.Space z.val p :=
  (ScalarSlice.relabel ((extChartAt I x).symm z.val) z.val p).hom
    (a ((extChartAt I x).symm z.val))

def LocallySmooth (I : ModelWithCorners ℝ E H) (a : ∀ y : M, ScalarSlice.Space y p) : Prop :=
  ∀ x : M, ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
    inChart I x V a ∈ subalgebra ((extChartAt I x).target ∩ V) p

theorem locallySmooth_iff (I : ModelWithCorners ℝ E H) (a : ∀ y : M, ScalarSlice.Space y p) :
    LocallySmooth I a ↔
      ∃ (U : Forms M ℝ p) (hu : ∀ x, ChartSmoothAt I U x),
        ∀ x, ScalarSlice.ofForm (hu x).slice = a x := by
  constructor
  · intro h
    let U : Forms M ℝ p := fun k z => ScalarSlice.rep (a z.1) k z
    have he (x : M) (k : Fin (p + 1)) (t : ordered p) :
        ScalarSlice.eval k t (a x) = U k (x, t.val) :=
      congrArg (ScalarSlice.eval k t) (ScalarSlice.ofForm_rep (a x)).symm
    have hu : ∀ x, ChartSmoothAt I U x := by
      intro x
      obtain ⟨V, ho, hx, hv⟩ := h x
      refine ⟨V, ho, hx, (smooth_iff_exists _ _).mpr ?_⟩
      exact ⟨(⟨_, hv⟩ : ↥(subalgebra ((extChartAt I x).target ∩ V) p)),
        fun z k t => he ((extChartAt I x).symm z.val) k t⟩
    exact ⟨U, hu, fun x => ScalarSlice.ext fun k t => (he x k t).symm⟩
  · rintro ⟨U, hu, he⟩ x
    obtain ⟨V, ho, hx, hs⟩ := hu x
    refine ⟨V, ho, hx, _, hs, funext fun z => ?_⟩
    unfold inChart
    rw [← he]
    rfl

theorem chart_pullSimplex {q : ℕ} {U : Forms M ℝ p}
    (σ : SimplexMap p q) (hu : ∀ x, ChartSmoothAt I U x) :
    ∀ x, ChartSmoothAt I (σ.pull U) x := by
  intro x
  obtain ⟨V, ho, hx, hv⟩ := hu x
  refine ⟨V, ho, hx, ?_⟩
  rw [σ.changeParameter_pull]
  exact hv.pullSimplex σ

theorem locallySmooth_pullback {q : ℕ} {a : ∀ y : M, ScalarSlice.Space y p}
    (ha : LocallySmooth I a) (σ : SimplexMap p q) :
    LocallySmooth I (fun x => (ScalarSlice.pullback σ x).hom (a x)) := by
  obtain ⟨U, hu, he⟩ := (locallySmooth_iff I a).mp ha
  have hs := chart_pullSimplex σ hu
  refine (locallySmooth_iff I _).mpr ⟨_, hs, fun x => ?_⟩
  rw [← he x]
  exact (ScalarSlice.pullback_ofForm σ (hu x).slice).symm

theorem locallySmooth_change {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {φ : N → M} {a : ∀ x : M, ScalarSlice.Space x p}
    (ha : LocallySmooth I a) (hφ : Continuous φ)
    (hs : ∀ y, ∃ (W : Set F) (g : F → E), IsOpen W ∧ extChartAt J y y ∈ W ∧
      ContDiffOn ℝ ∞ g W ∧ EqOn (writtenInExtChartAt J I y φ) g ((extChartAt J y).target ∩ W)) :
    LocallySmooth J (fun y => (ScalarSlice.relabel (φ y) y p).hom (a (φ y))) := by
  obtain ⟨U, hu, he⟩ := (locallySmooth_iff I a).mp ha
  refine (locallySmooth_iff J _).mpr ⟨changeParameter φ U,
    fun y => (hu (φ y)).changeParameter hφ.continuousAt (hs y), fun y => ?_⟩
  rw [← he (φ y)]
  rfl

end GlobalResolutions.Kernel.Bar.ScalarFamily
