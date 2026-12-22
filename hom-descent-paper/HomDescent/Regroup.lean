module

public import HomDescent.MatrixEquiv
public import HomDescent.ScaleBlocks
public import HomDescent.SignedTensor
public import HomDescent.TensorBlocks
public import Mathlib.Data.Fintype.BigOperators

/-!
# Regrouping the shifted generator blocks

The entry indexed by a source fiber, form degree and target fiber is
the corresponding coordinate of a single operator on total generators.
Both product decompositions are continuous linear equivalences.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N) (P : Fibers.{u,u,u,u})

/-- The full completed target with all form and fiber degrees. -/
abbrev totalTensor (n : ℕ) :=
  Projective.completion (F.V n) (∀ t, P.C t)

/-- The completed target of a single entry, independent of the source fiber. -/
abbrev blockTensor (n : ℕ) (i : Fin (N + 1)) (j : P.J) :=
  Projective.completion (F.fiber i.val (F.index n i.val)).E (P.C j)

/-- The intermediate tensor after inserting the target fiber. -/
abbrev expandedTensor (n : ℕ) (i : Fin (N + 1)) :=
  Projective.completion (F.fiber i.val (F.index n i.val)).E (∀ t, P.C t)

variable [DecidableEq P.J]

theorem blockIncl_eq (n : ℕ) (i : Fin (N + 1)) (j : P.J) :
    (F.totalTensor P n).blockIncl (F.blockTensor P n) i j =
      ((F.expandedTensor P n i).map (F.totalTensor P n)
        (.single ℂ (fun q : Fin (N + 1) ↦ (F.fiber q.val (F.index n q.val)).E) i)).comp
          ((F.blockTensor P n i j).right (F.expandedTensor P n i) (.single ℂ P.C j)) := by
  apply (F.blockTensor P n i j).hom_ext
  intro a c
  rw [ContinuousLinearMap.comp_apply, Projective.right_tmul, Projective.map_tmul]
  exact (F.totalTensor P n).blockIncl_tmul (F.blockTensor P n) i j a c

variable [DecidableEq P.I]

/-- Assemble all generator entries at one shifted level. -/
def regroup (n : ℕ) :
    (F.shifted P).blocks.X n ≃L[ℂ] ((∀ s, P.B s) →L[ℂ] (F.totalTensor P n).X) :=
  (OperatorMatrix.equiv P.B (fun i j ↦ (F.blockTensor P n i j).X)).trans
    ((ContinuousLinearEquiv.refl ℂ (∀ s, P.B s)).arrowCongr
      ((F.totalTensor P n).blocks (F.blockTensor P n)).symm)

theorem blocks_regroup (n : ℕ) (x : (F.shifted P).blocks.X n) (v : ∀ s, P.B s) :
    (F.totalTensor P n).blocks (F.blockTensor P n) (F.regroup P n x v) =
      OperatorMatrix.equiv P.B (fun i j ↦ (F.blockTensor P n i j).X) x v :=
  ((F.totalTensor P n).blocks (F.blockTensor P n)).apply_symm_apply _

theorem blockProj_regroup (n : ℕ) (x : (F.shifted P).blocks.X n) (v : ∀ s, P.B s)
    (i : Fin (N + 1)) (j : P.J) :
    (F.totalTensor P n).blockProj (F.blockTensor P n) i j (F.regroup P n x v) =
      ∑ s : P.I, x (s, i, j) (v s) := by
  rw [← Projective.blocks_apply, F.blocks_regroup]
  exact OperatorMatrix.equiv_apply P.B (fun q t ↦ (F.blockTensor P n q t).X) x v i j

theorem blockProj_regroup_single (n : ℕ) (x : (F.shifted P).blocks.X n) (s : P.I)
    (v : P.B s) (i : Fin (N + 1)) (j : P.J) :
    (F.totalTensor P n).blockProj (F.blockTensor P n) i j
      (F.regroup P n x (Pi.single s v)) = x (s, i, j) v := by
  rw [← Projective.blocks_apply, F.blocks_regroup]
  exact OperatorMatrix.assemble_single P.B (fun q t ↦ (F.blockTensor P n q t).X) x s v i j

/-- Regrouping as a sum of inclusions, in the original order of the three indices. -/
theorem regroup_apply (n : ℕ) (x : (F.shifted P).blocks.X n) (v : ∀ s, P.B s) :
    F.regroup P n x v = ∑ z : P.I × Fin (N + 1) × P.J,
      (F.totalTensor P n).blockIncl (F.blockTensor P n) z.2.1 z.2.2 (x z (v z.1)) := by
  rw [← ((F.totalTensor P n).blocks (F.blockTensor P n)).symm_apply_apply (F.regroup P n x v),
    Projective.blocks_symm_apply, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Projective.blocks_apply, F.blockProj_regroup]
  exact map_sum _ _ _

/-- The two successive tensor maps used by the generator-coordinate formula. -/
theorem regroup_sum (n : ℕ) (x : (F.shifted P).blocks.X n) (v : ∀ s, P.B s) :
    F.regroup P n x v = ∑ z : P.I × Fin (N + 1) × P.J,
      (F.expandedTensor P n z.2.1).map (F.totalTensor P n)
        (.single ℂ (fun q : Fin (N + 1) ↦ (F.fiber q.val (F.index n q.val)).E) z.2.1)
        ((F.blockTensor P n z.2.1 z.2.2).right (F.expandedTensor P n z.2.1)
          (.single ℂ P.C z.2.2) (x z (v z.1))) := by
  rw [F.regroup_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  exact DFunLike.congr_fun (F.blockIncl_eq P n z.2.1 z.2.2) _

end HomDescent.FormScale
