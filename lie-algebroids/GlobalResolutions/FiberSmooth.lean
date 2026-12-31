module

public import GlobalResolutions.FiberForm
public import GlobalResolutions.ScalarValueRange

@[expose] public section

/-!
# Smooth fiber forms over parameter spaces

Each contraction is a jointly smooth alternating field on the closed
simplex. The chart neighborhood can depend on the dual label.
-/

open Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A G : Type*} [CommRing A] [AddCommGroup G] [Module A G] {p k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]

/-- Joint smoothness of the contractions on a parameter set. -/
def SmoothOn {P : Set E} {χ : P → ↥(ordered p) → A →+* ℝ}
    (b : FiberForm χ G (Times p) k) : Prop :=
  ∀ l : G →ₗ[A] A, ∃ F : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
    Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = contract b l x t v

/-- Joint smoothness of the contractions in parameter charts. -/
def SmoothIn (J : ModelWithCorners ℝ D K) {χ : M → ↥(ordered p) → A →+* ℝ}
    (b : FiberForm χ G (Times p) k) : Prop :=
  ∀ l : G →ₗ[A] A, ∃ F : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
    ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = contract b l x t v

section Parameters

variable {P : Set E} {χ : P → ↥(ordered p) → A →+* ℝ}

/-- Restrict a field and its family of scalar evaluations to the same parameter subset. -/
def restrict (W : Set E) (b : FiberForm χ G (Times p) k) :
    FiberForm (fun y : ↥(P ∩ W) => χ ⟨y.val, y.property.1⟩) G (Times p) k :=
  fun y => b ⟨y.val, y.property.1⟩

theorem SmoothOn.restrict {b : FiberForm χ G (Times p) k} (hb : SmoothOn b) (W : Set E) :
    SmoothOn (restrict W b) := by
  intro l
  obtain ⟨F, hs, he⟩ := hb l
  exact ⟨_, hs.change (SmoothParameter.restrict (inter_subset_left (t := W))),
    fun _ t v => he _ t v⟩

variable {ι : Type*}

/-- Test smoothness on an arbitrary open cover of the parameter set. -/
theorem smoothOn_iff_restrict (b : FiberForm χ G (Times p) k) (W : ι → Set E)
    (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i) :
    SmoothOn b ↔ ∀ i, SmoothOn (restrict (W i) b) := by
  refine ⟨fun h i => h.restrict (W i), ?_⟩
  intro h l
  choose F hs he using fun i => h i l
  choose index hm using fun x : P => mem_iUnion.mp (hc x.property)
  let S : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ :=
    fun x => F (index x) ⟨x.val, x.property, hm x⟩
  have hS (x : P) (t : ordered p) (v : Fin k → Times p) :
      S x t v = contract b l x t v :=
    he (index x) ⟨x.val, x.property, hm x⟩ t v
  refine ⟨S, ?_, hS⟩
  intro x t
  obtain ⟨U, g, hU, hx, hg, eg⟩ := hs (index x) ⟨x.val, x.property, hm x⟩ t
  refine ⟨Prod.fst ⁻¹' W (index x) ∩ U, g, ((ho _).preimage continuous_fst).inter hU,
    ⟨hm x, hx⟩, hg.mono inter_subset_right, ?_⟩
  intro y s hy
  let z : ↥(P ∩ W (index x)) := ⟨y.val, y.property, hy.1⟩
  refine Eq.trans ?_ (eg z s hy.2)
  exact ContinuousAlternatingMap.ext fun v => (hS y s v).trans (he (index x) z s v).symm

/-- Compatible fields on the covering pieces glue to a unique smooth field. -/
theorem gluing (χ : P → ↥(ordered p) → A →+* ℝ) (W : ι → Set E)
    (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)
    (a : ∀ i, FiberForm (fun y : ↥(P ∩ W i) => χ ⟨y.val, y.property.1⟩) G (Times p) k)
    (hs : ∀ i, SmoothOn (a i))
    (he : ∀ i j (x : P) (hi : x.val ∈ W i) (hj : x.val ∈ W j),
      a i ⟨x.val, x.property, hi⟩ = a j ⟨x.val, x.property, hj⟩) :
    ∃! b : FiberForm χ G (Times p) k, SmoothOn b ∧ ∀ i, restrict (W i) b = a i := by
  choose index hm using fun x : P => mem_iUnion.mp (hc x.property)
  let b : FiberForm χ G (Times p) k := fun x => a (index x) ⟨x.val, x.property, hm x⟩
  have agree (i : ι) : restrict (W i) b = a i := by
    funext y
    let x : P := ⟨y.val, y.property.1⟩
    exact he (index x) i x (hm x) y.property.2
  have hb : SmoothOn b := by
    refine (smoothOn_iff_restrict b W ho hc).mpr fun i => ?_
    rw [agree i]
    exact hs i
  refine ⟨b, ⟨hb, agree⟩, fun c h => ?_⟩
  funext x
  exact congrFun (h.2 (index x)) ⟨x.val, x.property, hm x⟩

end Parameters

section Charts

variable {χ : M → ↥(ordered p) → A →+* ℝ}

/-- Each label may use its own parameter neighborhood in the chosen chart. -/
theorem smoothIn_iff_chart (J : ModelWithCorners ℝ D K) (b : FiberForm χ G (Times p) k) :
    SmoothIn J b ↔ ∀ (l : G →ₗ[A] A) (x : M),
      ∃ V : Set D, IsOpen V ∧ extChartAt J x x ∈ V ∧
        ∃ F : ↥((extChartAt J x).target ∩ V) → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
          Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧
          ∀ y t v, F y t v = contract b l ((extChartAt J x).symm y.val) t v := by
  constructor
  · intro h l x
    obtain ⟨F, hF, he⟩ := h l
    obtain ⟨V, ho, hx, hs⟩ := hF x
    exact ⟨V, ho, hx, _, hs, fun _ t v => he _ t v⟩
  · intro h l
    choose V ho hx F hs he using h l
    let center (x : M) : ↥((extChartAt J x).target ∩ V x) :=
      ⟨extChartAt J x x, mem_extChartAt_target x, hx x⟩
    let S : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ := fun x => F x (center x)
    have hS (x : M) (t : ordered p) (v : Fin k → Times p) :
        S x t v = contract b l x t v := by
      simpa only [S, center, extChartAt_to_inv] using he x (center x) t v
    refine ⟨S, ?_, hS⟩
    intro x
    refine ⟨V x, ho x, hx x, ?_⟩
    have eq : (fun y : ↥((extChartAt J x).target ∩ V x) => S ((extChartAt J x).symm y.val)) =
        F x := by
      funext y t
      exact ContinuousAlternatingMap.ext fun v => (hS _ t v).trans (he x y t v).symm
    rw [eq]
    exact hs x

/-- Smooth local fields on common chart neighborhoods suffice. -/
theorem smoothIn_of_chart (J : ModelWithCorners ℝ D K) (b : FiberForm χ G (Times p) k)
    (h : ∀ x : M, ∃ V : Set D, IsOpen V ∧ extChartAt J x x ∈ V ∧
      SmoothOn (χ := fun y : ↥((extChartAt J x).target ∩ V) => χ ((extChartAt J x).symm y.val))
        (fun y => b ((extChartAt J x).symm y.val))) :
    SmoothIn J b := by
  refine (smoothIn_iff_chart J b).mpr fun l x => ?_
  obtain ⟨V, ho, hx, hs⟩ := h x
  exact ⟨V, ho, hx, hs l⟩

end Charts

end GlobalResolutions.Kernel.CE.FiberForm
