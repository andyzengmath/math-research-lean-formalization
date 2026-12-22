module

public import Submersion.Manifold

/-!
# Nonflatness at every submersion point

Corollary 7.7 of the higher-dimensional paper and the negative direction of Theorem 4
of the interval paper. We use mathlib's chart definition of a smooth submersion, on
manifolds without boundary. The proof works starting in base dimension two.
-/

@[expose] public section

noncomputable section

open Module Filter Topology
open scoped Manifold ContDiff

namespace Submersion.Mfld

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y}

/-- In the chosen charts, subtracting the coordinates of the two centers preserves
the commuting square with the first projection. -/
private theorem centered {x : X}
    (h : Manifold.IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p x) :
    ∀ᶠ z in 𝓝 x, (h.equiv (h.domChart z - h.domChart x)).1 =
      h.codChart (p z) - h.codChart (p x) := by
  have formula (y : X) (hy : y ∈ h.domChart.source) :
      (h.equiv (h.domChart y)).1 = h.codChart (p y) := by
    let c := h.domChart.extend 𝓘(ℝ, E)
    have hy' : y ∈ c.source := by simpa [c] using hy
    have eq := h.writtenInCharts (c.map_source hy')
    change h.codChart (p (c.symm (c y))) = (h.equiv (h.domChart y)).1 at eq
    rw [c.left_inv hy'] at eq
    exact eq.symm
  filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with z hz
  rw [map_sub, Prod.fst_sub, formula z hz, formula x h.mem_domChart_source]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space Y] [IsManifold 𝓘(ℝ, F) ∞ Y]

/-- Only submersivity at the specified point is needed to obstruct this stalk. -/
theorem stalk_obstruction (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) {x : X}
    (h : Manifold.IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p x)
    (base : 2 ≤ finrank ℝ F) (fiber : finrank ℝ F < finrank ℝ E) :
    Obstruction (stalkPull hp x) 2 := by
  let i := LinearMap.inr ℝ F h.complement
  let j := h.equiv.symm.toLinearEquiv.toLinearMap.comp i
  have : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective j (h.equiv.symm.injective.comp LinearMap.inr_injective)
  have positive : 1 ≤ finrank ℝ h.complement := by
    have dim := h.equiv.toLinearEquiv.finrank_eq
    rw [finrank_prod] at dim
    omega
  obtain ⟨f, hf⟩ := chart_equiv h.codChart h.codChart_mem_maximalAtlas h.mem_codChart_source
    (ContinuousLinearEquiv.refl ℝ F)
  obtain ⟨g, hg⟩ := chart_equiv h.domChart h.domChart_mem_maximalAtlas h.mem_domChart_source
    h.equiv
  apply (projection_obstruction base positive).2.congr f g
  intro a
  obtain ⟨a, rfl⟩ := germ_surjective _ a
  apply Subtype.ext
  change (g (germ (𝓝 0) (projection F h.complement a))).val =
    (f (germ (𝓝 0) a)).val.compTendsto p (hp.continuous.tendsto x)
  rw [hg, hf]
  exact Germ.coe_eq.mpr (show
    (fun z ↦ a.val (h.equiv (h.domChart z - h.domChart x)).1) =ᶠ[𝓝 x]
      (fun z ↦ a.val (h.codChart (p z) - h.codChart (p x))) from
        (centered h).mono fun _ eq ↦ congrArg a.val eq)

/-- Global and pointwise two-generator tensor obstructions. Surjectivity is unnecessary. -/
theorem submersion_obstruction [Nonempty X]
    (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (base : 2 ≤ finrank ℝ F) (fiber : finrank ℝ F < finrank ℝ E) :
    Obstruction (pull hp.contMDiff) 2 ∧ ∀ x, Obstruction (stalkPull hp.contMDiff x) 2 := by
  have stalk (x : X) := stalk_obstruction hp.contMDiff (hp.isSubmersionAt x) base fiber
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨global_of_stalk hp.contMDiff x (stalk x), stalk⟩

theorem submersion_nonflat [Nonempty X]
    (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (base : 2 ≤ finrank ℝ F) (fiber : finrank ℝ F < finrank ℝ E) :
    ¬ (pull hp.contMDiff).Flat ∧ ∀ x, ¬ (stalkPull hp.contMDiff x).Flat := by
  obtain ⟨global, localAt⟩ := submersion_obstruction hp base fiber
  exact ⟨global.not_flat, fun x ↦ (localAt x).not_flat⟩

end Submersion.Mfld
