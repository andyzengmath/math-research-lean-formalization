module

public import Resolution.Bundle.Unique
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Resolution.Bundle.Topology

/-!
# Sections with values in convex sets

Let `W` be a smooth real vector bundle of finite rank over a finite-dimensional `σ`-compact
Hausdorff manifold. Let a convex set be given in the exterior algebra of the fibre `W_s` for every
point `(s, ξ)` of the total space of `W`. If near every point of the total space there is a smooth
section with values in these sets, then there is a global smooth section with values in these sets.
The proof uses a smooth partition of unity on the total space. The local sections can be given in a
chart of the bundle, because they can be extended from a smaller neighborhood of a point to the
total space.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

/-- A family of exterior elements which near every point agrees with a smooth section is a smooth
section. -/
theorem mem_exteriorSections_of_eventually
    {a : ∀ x : TotalSpace F W, ExteriorAlgebra ℝ (W x.proj)}
    (h : ∀ x₀, ∃ b : exteriorSections E F W, ∀ᶠ x in nhds x₀, a x = b.1 x) :
    a ∈ exteriorSections E F W := by
  refine ⟨fun x ↦ ?_, smoothExterior_iff.mpr fun e _ x hx ↦ ?_⟩
  · obtain ⟨b, hb⟩ := h x
    rw [hb.self_of_nhds]
    exact b.2.1 x
  · obtain ⟨b, hb⟩ := h x
    exact (smoothExterior_iff.mp b.2.2 e x hx).congr (hb.mono fun y hy ↦ by rw [hy])

variable [FiniteDimensional ℝ F]

/-! ### Extension of local sections -/

section Extension

variable [IsManifold 𝓘(ℝ, E) ∞ S]

theorem proj_point_mem_chartDomain {s : S} {p : E × Coord (Module.finrank ℝ F)}
    (hp : p ∈ tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F)) :
    ((Parametrization.chart E F W s).point p).proj ∈ chartDomain E F W s :=
  ⟨(chartAt E s).map_target hp.1, hp.2⟩

theorem chartCoordinates_point {s : S} {p : E × Coord (Module.finrank ℝ F)}
    (hp : p ∈ tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F)) :
    chartCoordinates E s ((Parametrization.chart E F W s).point p) = p :=
  Prod.ext ((chartAt E s).right_inv hp.1)
    ((frameMap_apply hp.2 _).symm.trans (frameMap_coframeMap hp.2 p.2))

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [FiniteDimensional ℝ E] [T2Space S]

/-- A section over a chart of the bundle agrees near every point of the chart with a smooth section
over the total space. -/
theorem exists_section_of_chart (s : S)
    (b : exteriorTail (smoothOn (tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F)))
      (Module.finrank ℝ F)) {x₀ : TotalSpace F W} (hx₀ : x₀.proj ∈ chartDomain E F W s) :
    ∃ a : exteriorSections E F W, ∀ᶠ x in nhds x₀,
      ∃ p : tube (Parametrization.chart E F W s).domain (Module.finrank ℝ F),
        (Parametrization.chart E F W s).point p = x ∧
          a.1 ((Parametrization.chart E F W s).point p) =
            exteriorHom ((Parametrization.chart E F W s).valueAt p) b.1 := by
  classical
  let κ := Parametrization.chart E F W s
  obtain ⟨χ, one, hχ⟩ := exists_bump 𝓘(ℝ, E) ((chartDomain E F W s).isOpen.mem_nhds hx₀)
  let value (x : TotalSpace F W) : ExteriorAlgebra ℝ (W x.proj) :=
    if h : x.proj ∈ chartDomain E F W s then
      ExteriorAlgebra.map (coframeMap (trivializationAt F W s) x.proj)
        (exteriorAt ⟨chartCoordinates E s x, chartCoordinates_mem h⟩ b.1)
    else 0
  have value_point (p : tube κ.domain (Module.finrank ℝ F)) :
      value (κ.point p) = exteriorHom (κ.valueAt p) b.1 := by
    refine (dite_eq_left (proj_point_mem_chartDomain p.2)).trans ?_
    rw [κ.exteriorHom_valueAt]
    exact congrArg (fun q ↦ ExteriorAlgebra.map (coframeMap κ.triv (κ.base p.1.1))
      (exteriorAt q b.1)) (Subtype.ext (chartCoordinates_point p.2))
  have mem (x) : value x ∈ ⨆ i : ℕ, ⋀[ℝ]^(i + 2) (W x.proj) := by
    by_cases h : x.proj ∈ chartDomain E F W s
    · rw [show value x = _ from dite_eq_left h]
      exact map_mem_iSup _ (tailAt _ b).2
    · rw [show value x = _ from dite_eq_right h]
      exact zero_mem _
  have continuous := FiberBundle.continuous_proj F W
  have smooth : SmoothExterior E fun x ↦ χ x.proj • value x := by
    refine smoothExterior_iff.mpr fun e _ x hx ↦ ?_
    by_cases hs : x.proj ∈ tsupport χ
    · have h := hχ hs
      refine smoothComponentsAt_of_trivialization (e := trivializationAt F W s)
        ((trivializationAt F W s).mem_source.mpr h.2) hx fun ℓ ↦ ?_
      have local_ := smoothComponentsAt_of_chart (b := b.1)
        (fun p ↦ (value_point p).trans (κ.exteriorHom_valueAt p b.1)) h ℓ
      refine ((pullBase F W χ).contMDiff.contMDiffAt.mul local_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      change ℓ (ExteriorAlgebra.map _ (χ y.proj • value y)) = χ y.proj * _
      rw [map_smul, map_smul, smul_eq_mul]
    · refine (smoothComponentsAt_const 0).congr ?_
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous).mem_nhds hs]
        with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, map_zero]
  refine ⟨⟨fun x ↦ χ x.proj • value x, fun x ↦ Submodule.smul_mem _ _ (mem x), smooth⟩, ?_⟩
  filter_upwards [continuous.continuousAt.eventually one,
    continuous.continuousAt ((chartDomain E F W s).isOpen.mem_nhds hx₀)] with x hx mem
  have point := point_chartCoordinates mem
  refine ⟨⟨chartCoordinates E s x, chartCoordinates_mem mem⟩, point, ?_⟩
  refine Eq.trans ?_ (value_point ⟨chartCoordinates E s x, chartCoordinates_mem mem⟩)
  have unit : χ (κ.point (chartCoordinates E s x)).proj = 1 :=
    (congrArg (fun y : TotalSpace F W ↦ χ y.proj) point).trans hx
  exact (congrArg (· • value (κ.point (chartCoordinates E s x))) unit).trans (one_smul ℝ _)

end Extension

/-! ### Partitions of unity -/

/-- **Smooth sections with values in convex sets.** Let the base be a finite-dimensional `σ`-compact
Hausdorff manifold. If near every point of the total space there is a smooth section with values in
the given convex sets, then there is a global smooth section with values in these sets. -/
theorem exists_section_mem [IsManifold 𝓘(ℝ, E) ∞ S] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
    [FiniteDimensional ℝ E] [T2Space S] [SigmaCompactSpace S]
    {P : ∀ x : TotalSpace F W, Set (ExteriorAlgebra ℝ (W x.proj))} (convex : ∀ x, Convex ℝ (P x))
    (h : ∀ x₀ : TotalSpace F W, ∃ a : exteriorSections E F W, ∀ᶠ x in nhds x₀, a.1 x ∈ P x) :
    ∃ a : exteriorSections E F W, ∀ x, a.1 x ∈ P x := by
  have : T2Space (TotalSpace F W) := t2Space_totalSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace E S
  have : SigmaCompactSpace (TotalSpace F W) := sigmaCompactSpace_totalSpace
  choose a ha using h
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E).prod 𝓘(ℝ, F))
    isClosed_univ (fun x₀ : TotalSpace F W ↦ interior {x | (a x₀).1 x ∈ P x})
    (fun _ ↦ isOpen_interior)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (ha x)⟩
  refine ⟨⟨fun x ↦ ∑ᶠ i, ρ i x • (a i).1 x, mem_exteriorSections_of_eventually fun x₀ ↦
    ⟨∑ i ∈ ρ.fintsupport x₀, (ρ i : TotalFunction E F W) • a i, ?_⟩⟩, fun x ↦ ?_⟩
  · filter_upwards [ρ.eventually_finsupport_subset x₀] with x hx
    let value : exteriorSections E F W →+ ExteriorAlgebra ℝ (W x.proj) :=
      AddMonoidHom.mk' (fun a ↦ a.1 x) fun _ _ ↦ rfl
    refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).trans
      (map_sum value (fun i ↦ (ρ i : TotalFunction E F W) • a i) _).symm
    exact hx ((ρ.mem_finsupport x).mpr (left_ne_zero_of_smul hi))
  · refine (convex x).finsum_mem (ρ.nonneg · x) (ρ.sum_eq_one (Set.mem_univ x)) fun i hi ↦ ?_
    exact interior_subset (s := {y | (a i).1 y ∈ P y}) (hρ i (subset_tsupport _ hi))

end Resolution
