module

public import HomDescent.ConnectionProducts
public import HomDescent.ScaleGenerators
public import HomDescent.FreeTower

/-!
# The signed generator tower of two smooth free modules

Both connection components come from the two smooth connections. Their
higher products are taken in the two orders before the result is projected
to the chosen level. These data supply all inputs of the comparison tower.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  {D : Curved.Coefficients A} {b N : ℕ} {F : FormScale D b N}

theorem Free.act_generator {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {gr : ℤ → Submodule ℂ E} (M : F.Free E gr)
    (ht : F.Defining) (B : F.AlgebraBounds) (n : ℕ) (v : F.V n) (e : E) :
    (M.conn ht B n).act ((B.level n).equiv.symm v) ((F.tensor E n).tmul (F.read n 1) e) =
      (F.tensor E n).tmul v e := by
  rw [M.act_tmul, (B.level n).equiv.apply_symm_apply]
  exact congrArg (fun w ↦ (F.tensor E n).tmul w e) ((B.level n).right_unit v)

namespace Pair

variable {P : Fibers.{u,u,u,u}} [DecidableEq P.I] [DecidableEq P.J]
  (M : F.Pair P) (R : F.Parametrix)

/-- The form-k generator component, including its two lifted products. -/
def entry (k : Fin (N + 1)) : Component (M.generators R) k.val where
  F n := (F.raw k n).E
  W := F.rawTensor (∀ s, P.B s) k
  Q := F.rawTensor (∀ t, P.C t) k
  p := F.rawStep k
  source := M.src.component M.defining M.bounds k
  target := M.tgt.component M.defining M.bounds k
  source_grade := M.src.component_grade M.defining M.bounds k
  target_grade := M.tgt.component_grade M.defining M.bounds k
  source_compat := M.src.component_compat M.defining M.bounds k
  target_compat := M.tgt.component_compat M.defining M.bounds k
  left n z := M.bounds.left n z.2.1 k
  right n z := M.bounds.right n z.2.1 k
  left_grade n z := M.bounds.left_grade n z.2.1 k
  right_grade n z := M.bounds.right_grade n z.2.1 k
  left_compat n z a w := by
    rw [M.link_eq]
    exact M.bounds.left_compat n z.2.1 k a w
  right_compat n z w a := by
    rw [M.link_eq]
    exact M.bounds.right_compat n z.2.1 k w a
  project := F.rawIn k
  left_drop n z a w := by
    rw [M.drop_eq]
    exact M.bounds.left_drop n z.2.1 k a w
  right_drop n z w a := by
    rw [M.drop_eq]
    exact M.bounds.right_drop n z.2.1 k w a
  asCoeff n := (M.bounds.level n).equiv.symm.toLinearEquiv.toLinearMap.comp
    (F.rawIn k n).toLinearMap
  asCoeff_grade n w := F.rawIn_grade k n w
  realize n := (F.rawTensor (∀ s, P.B s) k n).map (F.tensor (∀ s, P.B s) n) (F.rawIn k n)
  realize_tmul n w x :=
    ((F.rawTensor (∀ s, P.B s) k n).map_tmul (F.tensor (∀ s, P.B s) n) (F.rawIn k n) w x).trans
      (M.src.act_generator M.defining M.bounds n (F.rawIn k n w) x).symm
  act_tmul n w a c :=
    (M.tgt.act_tmul M.defining M.bounds n ((M.bounds.level n).equiv.symm (F.rawIn k n w))
      a c).symm

/-- Both sums on generators are consequences of the homogeneous decomposition. -/
def connection : FreeConnection (M.generators R) where
  part := M.entry R
  source n x := (M.src.sum_components M.defining M.bounds n x).symm
  target := {
    coeff := fun n ↦ (M.bounds.level n).equiv.symm.toLinearEquiv.toLinearMap
    unit := fun n ↦ (F.tensor (∀ t, P.C t) n).tmul (F.read n 1)
    pure := fun n z c ↦ (M.tgt.act_generator M.defining M.bounds n z c).symm
    differential := fun _ _ ↦ rfl
    parity := fun _ _ ↦ rfl
    action := fun n z w c ↦
      M.tgt.act_tmul M.defining M.bounds n ((M.bounds.level n).equiv.symm z) w c
    generator := fun n c ↦ (M.tgt.sum_components M.defining M.bounds n c).symm }

/-- The full analytic tower associated to the smooth input pair. -/
def freeTower (t : F.Smoothers) : FreeTower where
  A := F.shifted P
  L := M.levels
  G := M.coordinates
  R := M.regularizer R
  X := M.generators R
  connection := M.connection R
  bound := rfl
  smoothers := F.smoothing P t

end Pair
end HomDescent.FormScale
