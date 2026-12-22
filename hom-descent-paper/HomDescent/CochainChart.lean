module

public import HomDescent.ModuleLevels
public import HomDescent.Corner
public import HomDescent.Limit

/-!
# Graded cochain coordinates on operator spaces

Surjectivity on each grade gives a chart whenever the target grades span.
For a finite family of blocks, the same finite set of degrees works at
every level and on the compatible tuples.
-/

@[expose] public section

noncomputable section
namespace HomDescent

section Charts

variable {E F H : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

/-- A topological linear identification respecting the grades and differential. -/
structure CochainChart (C : Cochain E) (D : Cochain F) where
  e : E ≃L[ℂ] F
  grade : ∀ i x, x ∈ C.grade i ↔ e x ∈ D.grade i
  chain : ∀ x, D.d (e x) = e (C.d x)

/-- Assemble a chart from a linear coordinate map onto every homogeneous piece. -/
def CochainChart.ofGrades (C : Cochain E) (D : Cochain F) (f : E →ₗ[ℂ] F)
    (inj : Function.Injective f) (degree : ∀ i x, x ∈ C.grade i → f x ∈ D.grade i)
    (onto : ∀ i y, y ∈ D.grade i → ∃ x, x ∈ C.grade i ∧ f x = y)
    (spans : (⨆ i, D.grade i) = ⊤) (chain : ∀ x, D.d (f x) = f (C.d x))
    (top : Topology.IsInducing f) : CochainChart C D := by
  have surj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    rw [← spans]
    apply iSup_le
    intro i y hy
    obtain ⟨x, _, hx⟩ := onto i y hy
    exact ⟨x, hx⟩
  let u := LinearEquiv.ofBijective f ⟨inj, surj⟩
  refine ⟨ContinuousLinearEquiv.ofIsHomeomorph u
    (u.toEquiv.isHomeomorph_iff_isInducing.mpr top), ?_, chain⟩
  intro i x
  change x ∈ C.grade i ↔ f x ∈ D.grade i
  refine ⟨degree i x, fun hx ↦ ?_⟩
  obtain ⟨z, hz, he⟩ := onto i (f x) hx
  rwa [← inj he]

variable {C : Cochain E} {D : Cochain F} {G : Cochain H}

/-- Use a chart and its inverse as the two maps of a split cochain inclusion. -/
def CochainChart.retract (chart : CochainChart C D) : CochainRetract C D where
  incl := chart.e.toContinuousLinearMap
  retr := chart.e.symm.toContinuousLinearMap
  incl_degree := by
    intro i x hx
    rw [add_zero]
    exact (chart.grade i x).mp hx
  retr_degree := by
    intro i y hy
    rw [add_zero]
    apply (chart.grade i (chart.e.symm y)).mpr
    rwa [chart.e.apply_symm_apply]
  incl_chain := chart.chain
  retr_chain y := by
    change C.d (chart.e.symm y) = chart.e.symm (D.d y)
    apply chart.e.injective
    simp only [← chart.chain, chart.e.apply_symm_apply]
  split := chart.e.symm_apply_apply

/-- Compose two splittings, reversing the order for the retractions. -/
def CochainRetract.trans (s : CochainRetract C D) (t : CochainRetract D G) :
    CochainRetract C G where
  incl := t.incl.comp s.incl
  retr := s.retr.comp t.retr
  incl_degree := by
    intro i x hx
    have hi := s.incl_degree i x hx
    rw [add_zero] at hi
    exact t.incl_degree i _ hi
  retr_degree := by
    intro i y hy
    have hi := t.retr_degree i y hy
    rw [add_zero] at hi
    exact s.retr_degree i _ hi
  incl_chain x := by simp only [ContinuousLinearMap.comp_apply, t.incl_chain, s.incl_chain]
  retr_chain y := by simp only [ContinuousLinearMap.comp_apply, s.retr_chain, t.retr_chain]
  split x := by simp only [ContinuousLinearMap.comp_apply, t.split, s.split]

end Charts

namespace Blocks.Differential

variable {B : Blocks} (D : B.Differential)

theorem spans (r : ℕ) : (⨆ i, (D.tower.C r).grade i) = ⊤ := by
  change (⨆ i, B.grade r i) = ⊤
  apply top_le_iff.mp
  intro x _
  rw [← B.sum_parts r x]
  apply Submodule.sum_mem
  intro i _
  exact le_iSup (B.grade r) i (B.part r i x).property

/-- Degree masks commute with postcomposition, hence preserve compatible tuples. -/
private def limitPart (i : ℤ) (x : D.tower.limit) : D.tower.limit :=
  ⟨fun r ↦ (B.part r i (x.val r)).val, fun r ↦ by
    change B.down (Nat.le_succ r) (B.part (r + 1) i (x.val (r + 1))).val =
      (B.part r i (x.val r)).val
    funext j
    apply ContinuousLinearMap.ext
    intro b
    erw [B.down_apply, B.part_apply, B.part_apply]
    by_cases h : B.degree j = i
    · rw [ite_eq_left h, ite_eq_left h]
      exact congrArg (fun f : B.X r ↦ f j b) (x.property r)
    · simp only [ite_eq_right h, zero_apply, map_zero]⟩

theorem limit_spans : (⨆ i, D.tower.limitC.grade i) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  have total : ∑ i ∈ B.support, D.limitPart i x = x := by
    apply D.tower.ext_limit
    intro r
    rw [map_sum]
    exact B.sum_parts r (x.val r)
  rw [← total]
  apply Submodule.sum_mem
  intro i _
  have hi : D.limitPart i x ∈ D.tower.limitC.grade i :=
    D.tower.mem_limitGrade.mpr fun r ↦ (B.part r i (x.val r)).property
  exact le_iSup D.tower.limitC.grade i hi

end Blocks.Differential
end HomDescent
