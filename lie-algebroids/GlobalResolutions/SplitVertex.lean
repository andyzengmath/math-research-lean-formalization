module

public import GlobalResolutions.SplitSimplexChange
public import GlobalResolutions.CEFormTest

@[expose] public section

/-!
# Vertices of the split simplicial sheaf

In simplex dimension zero every positive symbol maps to zero. Both differential
tests have positive output degree, so any jointly smooth base gives a unique
full dg map for each source differential.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.SplitSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {σ : P → ↥(ordered 0) → N}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)}

private theorem positive_eq_zero (d : ℤ) (hd : 0 < d) :
    ∀ z ∈ (ScalarFamily.ringGrade P 0).grade.part d, z = 0 :=
  (ScalarFamily.part P 0 d).eq_bot_iff.mp (ScalarFamily.part_outside P 0 (Or.inr hd))

theorem vertex_symbol (a : SplitSimplex I N E Q P 0) (i : ℕ) (l : E i) :
    a.map.hom (symbol C^∞⟮I, N; ℝ⟯ E i l) = 0 :=
  positive_eq_zero (P := P) (CE.degree i)
    (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg i) zero_lt_one) _
    (a.map.preserves (symbol_mem C^∞⟮I, N; ℝ⟯ E i l))

theorem vertex_ext {a b : SplitSimplex I N E Q P 0} (h : a.base = b.base) : a = b := by
  refine ext h (CE.ext ?_ ?_)
  · intro f
    refine ScalarFamily.ext_dimension_zero ⟨vertex 0, vertex_mem_ordered 0⟩ fun x => ?_
    rw [a.on_functions, b.on_functions, h]
  · exact fun i l => (a.vertex_symbol i l).trans (b.vertex_symbol i l).symm

/-- Every graded map into a zero-simplex respects the differentials. -/
theorem vertex_commutes
    (Φ : ScalarMap (grading C^∞⟮I, N; ℝ⟯ E) (ScalarFamily.ringGrade P 0))
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) :
    Φ.Commutes Q (ScalarFamily.dg P 0) := by
  rw [commutes_iff_below (p := 0) _ _ _ (positive_eq_zero (P := P))]
  exact ⟨fun hp => (Nat.not_lt_zero 0 hp).elim, fun i hi => (Nat.not_lt_zero (i + 1) hi).elim⟩

/-- Extend the coefficient pullback by zero on all positive slots. -/
def vertexOfJoint (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) (h : Joint I σ) :
    SplitSimplex I N E Q P 0 := by
  let v : Values E (functions h) :=
    { value _ := 0
      coeff _ _ _ := by simp
      degree_mem _ _ := zero_mem _ }
  have hc : (ScalarFamily.ringGrade P 0).GradedComm := ScalarFamily.gradedComm P 0
  exact ⟨σ, h, v.extend hc, scalarMap_ext (v.extend_coeff hc), vertex_commutes _ Q⟩

theorem existsUnique_vertex (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) (h : Joint I σ) :
    ∃! a : SplitSimplex I N E Q P 0, a.base = σ :=
  ⟨vertexOfJoint Q h, rfl, fun _ ha => vertex_ext ha⟩

def vertexEquiv (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) (P : Set X) :
    SplitSimplex I N E Q P 0 ≃ {σ : P → ↥(ordered 0) → N // Joint I σ} where
  toFun a := ⟨a.base, a.joint⟩
  invFun b := vertexOfJoint Q b.property
  left_inv _ := vertex_ext rfl
  right_inv _ := rfl

theorem vertexEquiv_apply (a : SplitSimplex I N E Q P 0) :
    vertexEquiv Q P a = ⟨a.base, a.joint⟩ := rfl

theorem vertexEquiv_symm_apply (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) (h : Joint I σ) :
    (vertexEquiv Q P).symm ⟨σ, h⟩ = vertexOfJoint Q h := rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y} {g : Y → X}

theorem change_vertexOfJoint (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) (h : Joint I σ)
    (hg : SmoothParameter g R P) :
    (vertexOfJoint Q h).change hg = vertexOfJoint Q (h.change hg) :=
  vertex_ext rfl

theorem vertexEquiv_change (a : SplitSimplex I N E Q P 0) (hg : SmoothParameter g R P) :
    vertexEquiv Q R (a.change hg) =
      ⟨fun y => (vertexEquiv Q P a).val ⟨g y, hg.maps y.property⟩,
        (vertexEquiv Q P a).property.change hg⟩ := rfl

end GlobalResolutions.Kernel.CE.SplitSimplex
