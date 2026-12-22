module

public import GlobalResolutions.AffineFlatFamily
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

/-!
# Smooth parameter manifolds and simplex faces

Use local smooth extensions in the product of the parameter manifold with
the ambient simplex space. On a finite-dimensional parameter manifold this
is equivalent to having smooth extensions on each parameter chart.
-/

open Set
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {E M V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local joint smoothness in a manifold parameter and through the faces
of a subset of a vector space. Only values on the subset are prescribed. -/
def SmoothFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (S : Set V) (f : M × V → F) : Prop :=
  ∀ p : M × V, p.2 ∈ S → ∃ (W : Set (M × V)) (g : M × V → F),
    IsOpen W ∧ p ∈ W ∧ ContMDiffOn ((𝓘(ℝ, E)).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ g W ∧
      EqOn f g ((univ ×ˢ S) ∩ W)

/-- Smooth changes of parameter preserve smoothness through faces. -/
theorem SmoothFamily.pullback {D N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace N] [ChartedSpace D N] {φ : N → M} {S : Set V} {f : M × V → F}
    (hf : SmoothFamily E S f) (hφ : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ φ) :
    SmoothFamily D S (fun p : N × V => f (φ p.1, p.2)) := by
  let j : N × V → M × V := fun p => (φ p.1, p.2)
  have hj : ContMDiff ((𝓘(ℝ, D)).prod 𝓘(ℝ, V)) ((𝓘(ℝ, E)).prod 𝓘(ℝ, V)) ∞ j :=
    (hφ.comp contMDiff_fst).prodMk contMDiff_snd
  intro p hp
  obtain ⟨W, g, hW, h, hg, he⟩ := hf (j p) hp
  refine ⟨j ⁻¹' W, g ∘ j, hW.preimage hj.continuous, h,
    hg.comp hj.contMDiffOn (mapsTo_preimage _ _), ?_⟩
  exact fun _ hy => he ⟨⟨mem_univ _, hy.1.2⟩, hy.2⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M] {S : Set V} {f : M × V → F}

/-- Restrict a manifold family to any parameter chart. -/
theorem SmoothFamily.in_chart (hf : SmoothFamily E S f) (c : M) :
    SmoothAlong ((chartAt E c).target ×ˢ S)
      (fun p => f ((chartAt E c).symm p.1, p.2)) := by
  let e := chartAt E c
  let D := e.target ×ˢ (univ : Set V)
  let j : E × V → M × V := fun p => (e.symm p.1, p.2)
  have hp : ContMDiffOn 𝓘(ℝ, E × V) 𝓘(ℝ, E) ∞ Prod.fst D :=
    contMDiffOn_iff_contDiffOn.mpr contDiffOn_fst
  have hq : ContMDiffOn 𝓘(ℝ, E × V) 𝓘(ℝ, V) ∞ Prod.snd D :=
    contMDiffOn_iff_contDiffOn.mpr contDiffOn_snd
  have hj : ContMDiffOn 𝓘(ℝ, E × V) ((𝓘(ℝ, E)).prod 𝓘(ℝ, V)) ∞ j D :=
    (contMDiffOn_chart_symm.comp hp (fun _ h => h.1)).prodMk hq
  intro p h
  obtain ⟨W, g, hW, hw, hg, he⟩ := hf (j p) h.2
  have hd : IsOpen D := e.open_target.prod isOpen_univ
  refine ⟨D ∩ j ⁻¹' W, g ∘ j, hj.continuousOn.isOpen_inter_preimage hd hW,
    ⟨⟨h.1, mem_univ _⟩, hw⟩, contMDiffOn_iff_contDiffOn.mp ?_, ?_⟩
  · exact hg.comp (hj.mono inter_subset_left) inter_subset_right
  · exact fun _ hy => he ⟨⟨mem_univ _, hy.1.2⟩, hy.2.2⟩

/-- Smooth extensions on the charts give intrinsic local extensions
at every parameter and every point of the closed simplex. -/
theorem smoothFamily_of_charts
    (hf : ∀ c : M, Extends ((chartAt E c).target ×ˢ S)
      (fun p => f ((chartAt E c).symm p.1, p.2))) : SmoothFamily E S f := by
  intro p h
  let e := chartAt E p.1
  let D := e.source ×ˢ (univ : Set V)
  let j : M × V → E × V := fun t => (e t.1, t.2)
  have hj : ContMDiffOn ((𝓘(ℝ, E)).prod 𝓘(ℝ, V)) 𝓘(ℝ, E × V) ∞ j D :=
    ((contMDiffOn_chart (x := p.1)).comp (contMDiffOn_fst (s := D)) (fun _ ht => ht.1)).prodMk_space
      contMDiffOn_snd
  obtain ⟨W, g, hW, hw, hg, he⟩ := hf p.1
  have hd : IsOpen D := e.open_source.prod isOpen_univ
  refine ⟨D ∩ j ⁻¹' W, g ∘ j, hj.continuousOn.isOpen_inter_preimage hd hW,
    ⟨⟨mem_chart_source E _, mem_univ _⟩, hw ⟨mem_chart_target E _, h⟩⟩, ?_, ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.mpr hg).comp (hj.mono inter_subset_left) inter_subset_right
  · intro t ht
    have eq : f (e.symm (e t.1), t.2) = g (j t) :=
      he (x := j t) ⟨e.map_source ht.2.1.1, ht.1.2⟩
    rw [e.left_inv ht.2.1.1] at eq
    exact eq

/-- Ordinary smooth initial data restrict smoothly to the chart target. -/
theorem extends_chart_of_contMDiff {k : M → F} (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ k)
    (c : M) : Extends (chartAt E c).target (fun t => k ((chartAt E c).symm t)) := by
  exact ⟨_, _, (chartAt E c).open_target, Subset.rfl,
    contMDiffOn_iff_contDiffOn.mp (hk.comp_contMDiffOn contMDiffOn_chart_symm), fun _ _ => rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem smoothFamily_iff_charts :
    SmoothFamily E S f ↔ ∀ c : M, Extends ((chartAt E c).target ×ˢ S)
      (fun p => f ((chartAt E c).symm p.1, p.2)) :=
  ⟨fun hf c => glue_extensions (hf.in_chart c), smoothFamily_of_charts⟩

theorem SmoothFamily.slice (hf : SmoothFamily E S f) (t : M) :
    Extends S (fun z => f (t, z)) := by
  have h := extends_slice (smoothFamily_iff_charts.mp hf t) (mem_chart_target E t)
  simpa only [(chartAt E t).left_inv (mem_chart_source E t)] using h

end GlobalResolutions.Affine