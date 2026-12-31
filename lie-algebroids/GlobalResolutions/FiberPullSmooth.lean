module

public import GlobalResolutions.FiberDirections
public import GlobalResolutions.FiberReindex

@[expose] public section

/-!
# Pulling back smooth fiber forms

The smoothness test on a fixed tuple pulls back by the linear part of
a simplex operator. Parameter changes simply reindex the scalar test.
-/

open Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A G : Type*} [CommRing A] [AddCommGroup G] [Module A G] {p q k : ℕ}

section Parameters

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : Set X} {R : Set Y}
    {χ : P → ↥(ordered p) → A →+* ℝ} {b : FiberForm χ G (Times p) k}

theorem SmoothOn.simplex (hb : SmoothOn b) (τ : SimplexMap p q) :
    SmoothOn (pull id (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
      τ.linear.toLinearMap b) :=
  (smoothOn_iff_apply _).mpr fun l v =>
    ((smoothOn_iff_apply _).mp hb l (τ.linear ∘ v)).simplex τ

theorem SmoothOn.change {g : Y → X} (hb : SmoothOn b) (hg : SmoothParameter g R P) :
    SmoothOn (pull (fun y : R => ⟨g y, hg.maps y.property⟩) id LinearMap.id b) :=
  (smoothOn_iff_apply _).mpr fun l v => ((smoothOn_iff_apply _).mp hb l v).change hg

end Parameters

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {χ : M → ↥(ordered p) → A →+* ℝ} {b : FiberForm χ G (Times p) k}

theorem SmoothIn.simplex (hb : SmoothIn J b) (τ : SimplexMap p q) :
    SmoothIn J (pull id (fun s : ordered q => ⟨τ.map s, τ.mapsTo_ordered s.property⟩)
      τ.linear.toLinearMap b) :=
  (smoothIn_iff_apply _ _).mpr fun l v =>
    ((smoothIn_iff_apply _ _).mp hb l (τ.linear ∘ v)).simplex τ

theorem SmoothIn.change {Y L R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {J' : ModelWithCorners ℝ Y L} {g : R → M} (hb : SmoothIn J b) (hg : ManifoldParameter J' J g) :
    SmoothIn J' (pull g id LinearMap.id b) :=
  (smoothIn_iff_apply _ _).mpr fun l v => ((smoothIn_iff_apply _ _).mp hb l v).change hg

end GlobalResolutions.Kernel.CE.FiberForm
