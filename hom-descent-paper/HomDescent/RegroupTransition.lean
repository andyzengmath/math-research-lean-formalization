module

public import HomDescent.Regroup
public import HomDescent.ScaleTensor

/-!
# Regrouping commutes with coefficient restriction

The transition on a total tensor acts separately on each form and fiber
block. Reading the generator matrix before or after this transition
therefore gives the same finite sum.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

theorem index_mono (q : ℕ) {m n : ℕ} (h : n ≤ m) : F.index n q ≤ F.index m q :=
  Nat.add_le_add_left h _

/-- Each coordinate of the total transition is the canonical map of its completions. -/
theorem down_apply {m n : ℕ} (h : n ≤ m) (a : F.V m) (i : Fin (N + 1)) :
    F.down h a i = F.restrict i.val (F.index_mono i.val h) (a i) := by
  refine (F.dense m).induction_on a (isClosed_eq
    ((continuous_apply i).comp (F.down h).continuous)
    ((F.restrict i.val (F.index_mono i.val h)).continuous.comp (continuous_apply i))) ?_
  intro x
  rw [F.down_read, F.read_apply, F.read_apply, F.restrict_read]

variable (P : Fibers.{u,u,u,u})

theorem blockProj_tensorDown {m n : ℕ} (h : n ≤ m) (x : (F.totalTensor P m).X)
    (i : Fin (N + 1)) (j : P.J) :
    (F.totalTensor P n).blockProj (F.blockTensor P n) i j (F.tensorDown (∀ t, P.C t) h x) =
      (F.blockTensor P m i j).map (F.blockTensor P n i j)
        (F.restrict i.val (F.index_mono i.val h))
        ((F.totalTensor P m).blockProj (F.blockTensor P m) i j x) := by
  have eq : ((F.totalTensor P n).blockProj (F.blockTensor P n) i j).comp
      ((F.totalTensor P m).map (F.totalTensor P n) (F.down h)) =
      ((F.blockTensor P m i j).map (F.blockTensor P n i j)
        (F.restrict i.val (F.index_mono i.val h))).comp
          ((F.totalTensor P m).blockProj (F.blockTensor P m) i j) := by
    apply (F.totalTensor P m).hom_ext
    intro a c
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Projective.map_tmul,
      Projective.blockProj_tmul, Projective.blockProj_tmul, Projective.map_tmul, F.down_apply]
  exact DFunLike.congr_fun eq x

variable [DecidableEq P.J] [DecidableEq P.I]

/-- The generator transition square for an arbitrary bounded operator matrix. -/
theorem regroup_down {m n : ℕ} (h : n ≤ m) (x : (F.shifted P).blocks.X m) (v : ∀ s, P.B s) :
    F.regroup P n ((F.shifted P).blocks.down h x) v =
      F.tensorDown (∀ t, P.C t) h (F.regroup P m x v) := by
  apply ((F.totalTensor P n).blocks (F.blockTensor P n)).injective
  funext i j
  erw [Projective.blocks_apply, Projective.blocks_apply, F.blockProj_regroup,
    F.blockProj_tensorDown, F.blockProj_regroup]
  erw [map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (F.shifted P).blocks.down_apply h x (s, i, j) (v s)

end HomDescent.FormScale
