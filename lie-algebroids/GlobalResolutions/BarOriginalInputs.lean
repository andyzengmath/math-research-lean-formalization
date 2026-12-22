module

public import GlobalResolutions.BarRefinement
public import GlobalResolutions.BarAssignments

@[expose] public section

/-!
# The differential and merger with the original assignments

Use the indices before any bar operation. The only extra index needed
for a component is the form degree at the new slot. The assignment
bijection separates this finite sum from the unbounded insertion counts.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k b : ℕ}

/-- A position together with a form degree at each original slot. -/
abbrev Original (p k b : ℕ) := Σ z : Position k b, Fin (blocks z.1).length → Fin (p + 1)

/-- Exchange the operand degrees and the new degree at each position. -/
def originalEquiv (p k b : ℕ) :
    (Σ _ : Original p k b, Fin (p + 1)) ≃
      Σ _ : Refined p k b, Fin (b + 1) → Fin (p + 1) := by
  refine (Equiv.sigmaAssoc (fun (z : Position k b)
    (_ : Fin (blocks z.1).length → Fin (p + 1)) => Fin (p + 1))).trans ?_
  refine Equiv.trans ?_ (Equiv.sigmaAssoc (fun (z : Position k b)
    (_ : ResultDegrees p z) => Fin (b + 1) → Fin (p + 1))).symm
  exact Equiv.sigmaCongrRight fun z => ((Equiv.sigmaEquivProd _ _).trans
    (z.assignments (Fin (p + 1)))).trans (Equiv.sigmaEquivProd _ _).symm

/-- Keep the original word and its degrees together and vary the position. -/
def originalPositionEquiv (p k b : ℕ) :
    (Σ z : ExpansionIndex p k, Fin ((blocks z.1).length - b)) ≃ Original p k b where
  toFun u := ⟨⟨u.1.1, u.2⟩, u.1.2⟩
  invFun u := ⟨⟨u.1.1, u.2⟩, u.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Operation

variable (o : Operation) {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- Original summand with new degree a, old operand degrees in word order. -/
def originalPart (u : Original p k o.removed) (a : Fin (p + 1)) : E → A :=
  let h := u.1.assignments (Fin (p + 1)) (u.2, a)
  o.component m f ⟨u.1, h.1⟩ h.2

def original (u : Original p k o.removed) (x : E) : A :=
  ∑ a, o.originalPart m f u a x

/-- All positions in one fixed homogeneous original word. -/
def originalGroup (z : ExpansionIndex p k) (x : E) : A :=
  ∑ i, o.original m f ⟨⟨z.1, i⟩, z.2⟩ x

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} (hf : ∀ i, SmoothForms P (f i))

include hf

theorem term_eq_original_sum (z : Position k o.removed) {x : E} (hx : x ∈ P) :
    o.term m f z x = ∑ α, o.original m f ⟨z, α⟩ x := by
  let g (r : ResultDegrees p z × o.Parts p) := o.component m f ⟨z, r.1⟩ r.2 x
  rw [o.term_eq_sum]
  simp_rw [o.refined_eq_sum_parts m f hf _ hx]
  have h := (z.assignments (Fin (p + 1))).sum_comp g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.symm

theorem group_eq_original_sum (j : Counts k) {x : E} (hx : x ∈ P) :
    o.group m f j x = ∑ α, o.originalGroup m f ⟨j, α⟩ x := by
  simp_rw [group, o.term_eq_original_sum m f hf _ hx, originalGroup]
  exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : Fin ((blocks j).length - o.removed))
      (α : Fin (blocks j).length → Fin (p + 1)) => o.original m f ⟨⟨j, i⟩, α⟩ x)

variable [FiniteDimensional ℝ E] [CompleteSpace A] (hP : UniqueDiffOn ℝ P)

include hP

theorem normal_original_parts :
    Normal P (fun z : Σ _ : Original p k o.removed, Fin (p + 1) =>
      o.originalPart m f z.1 z.2) (o.total m f) :=
  (o.normal_components m f hf hP).reindex (originalEquiv p k o.removed) _ (fun _ => rfl)

/-- Arbitrary finite sums over the original tuple, position and form degrees. -/
theorem normal_original : Normal P (o.original m f) (o.total m f) :=
  (o.normal_original_parts m f hf hP).regroup hP

theorem normal_originalGroup : Normal P (o.originalGroup m f) (o.total m f) :=
  ((o.normal_original m f hf hP).reindex (originalPositionEquiv p k o.removed)
    (fun u => o.original m f ⟨⟨u.1.1, u.2⟩, u.1.2⟩) (fun _ => rfl)).regroup hP

end Operation

end GlobalResolutions.Kernel.Bar
