module

public import GlobalResolutions.BarSimplexDifferential
public import GlobalResolutions.BarCharts

@[expose] public section

/-!
# Simplex operators in a family chart

The two variables are independent. Pullback along a simplex
operator therefore uses the same parameter chart and the same
open neighborhood as the original family.
-/

open GlobalResolutions.Kernel.Twist
open scoped Manifold

namespace GlobalResolutions.Kernel.Bar

variable {p q k : ℕ} {E F A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem SimplexMap.changeParameter_pull (σ : SimplexMap p q) (g : F → E) (v : Forms E A p) :
    changeParameter g (σ.pull v) = σ.pull (changeParameter g v) := by
  funext b y
  simp only [changeParameter, SimplexMap.pull, SimplexMap.pullForm, formComponent]
  split <;> rfl

theorem SimplexMap.family_pull (σ : SimplexMap p q) (f : Input k → Forms E A p) (g : F → E) :
    family (fun i => σ.pull (f i)) g = fun i => σ.pull (family f g i) :=
  funext fun i => σ.changeParameter_pull g (f i)

theorem flatAt_family_iff (f : Input k → Forms E A p) (g : F → E) (y : F) :
    FlatAt (family f g) y ↔ FlatAt f (g y) := by
  simp only [FlatAt, family, Function.comp_apply, curvature, changeParameter_product,
    changeParameter_differential]
  rfl

variable {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : Input k → Forms M A p}

theorem ChartSmooth.pullSimplex (hf : ChartSmooth I f) (σ : SimplexMap p q) :
    ChartSmooth I (fun i => σ.pull (f i)) := by
  intro x
  obtain ⟨V, hV, hx, hs⟩ := hf x
  refine ⟨V, hV, hx, ?_⟩
  rw [σ.family_pull]
  exact fun i => (hs i).pullSimplex σ

theorem FlatAt.pullSimplex_chart {x : M} (h : FlatAt f x) (hf : ChartSmooth I f)
    (σ : SimplexMap p q) : FlatAt (fun i => σ.pull (f i)) x := by
  obtain ⟨V, _, hx, hs⟩ := hf x
  let g := (extChartAt I x).symm
  let y := extChartAt I x x
  have hy : g y = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hy' : y ∈ (extChartAt I x).target ∩ V := ⟨mem_extChartAt_target x, hx⟩
  have h' : FlatAt (family f g) y := (flatAt_family_iff _ _ _).mpr (hy.symm ▸ h)
  have hp := h'.pullSimplex (fun a => hs (.inl a)) hy' σ
  rw [← σ.family_pull, flatAt_family_iff, hy] at hp
  exact hp

end GlobalResolutions.Kernel.Bar
