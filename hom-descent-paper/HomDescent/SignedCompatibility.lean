module

public import HomDescent.SignedAction

/-!
# Adjacent transitions of the signed connection columns

Restriction projects the coefficient of the input block. Expansion also
includes its target fiber, which is fixed by the transition. The two
insertions use opposite orders of coefficient multiplication.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe ui us ux ua ub ud

variable {B : Blocks.{ui,us,ux}} {P : Factors B} {L : B.ModuleLevels}
  {G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower} {R : G.Regularizer}

namespace Component

variable {A : GeneratorCoordinates P L G R} {k : ℕ} (F : Component A k)

private theorem restrict_compat (n : ℕ) (i : B.I) (u : B.Block (n + 1) i) (b : G.B) :
    (P.tensor (n + 1) i).map (P.tensor n i) (P.p n i) (A.restrict (n + 1) i u b) =
      A.restrict n i ((B.p i (Nat.le_succ n)).comp u) b := by
  rw [A.restrict_apply, A.restrict_apply, ContinuousLinearMap.comp_apply, P.natural]

private theorem expand_compat (n : ℕ) (i : B.I) (u : B.Block (n + 1) i) :
    (A.expanded (n + 1) i).post (A.expanded n i) G.B (P.p n i) (A.expand (n + 1) i u) =
      A.expand n i ((B.p i (Nat.le_succ n)).comp u) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [Projective.post_apply, ContinuousLinearMap.comp_apply, A.expand_apply, A.expand_apply,
    ← restrict_compat (A := A) n i u b]
  have h := (P.tensor (n + 1) i).right_compat (A.expanded (n + 1) i)
    (P.tensor n i) (A.expanded n i) (A.targetIncl i) (P.p n i)
  exact DFunLike.congr_fun h (A.restrict (n + 1) i u b)

private theorem target_post (n : ℕ) (i : B.I) :
    (F.Q (n + 1)).post (F.Q n) (P.C i) (F.p n) ((F.target (n + 1)).comp (A.targetIncl i)) =
      (F.target n).comp (A.targetIncl i) := by
  apply ContinuousLinearMap.ext
  intro c
  exact F.target_compat n (A.targetIncl i c)

theorem targetOp_compat (n : ℕ) (i : B.I) (u : B.Block (n + 1) i) (b : G.B) :
    (G.tensor (n + 1 + k)).map (G.tensor (n + k)) (G.link (Nat.add_right_comm n 1 k))
      (F.targetOp (n + 1) i u b) = F.targetOp n i ((B.p i (Nat.le_succ n)).comp u) b := by
  have h := (P.tensor (n + 1) i).insert_compat (F.Q (n + 1)) (G.tensor (n + 1 + k))
    (P.tensor n i) (F.Q n) (G.tensor (n + k)) (F.left (n + 1) i) (F.left n i)
    (P.p n i) (F.p n) (G.link (Nat.add_right_comm n 1 k)) (F.left_compat n i)
    ((F.target (n + 1)).comp (A.targetIncl i))
  rw [F.target_post n i] at h
  rw [F.targetOp_apply, F.targetOp_apply, ← restrict_compat (A := A) n i u b]
  exact DFunLike.congr_fun h (A.restrict (n + 1) i u b)

theorem sourceOp_compat (n : ℕ) (i : B.I) (u : B.Block (n + 1) i) (b : G.B) :
    (G.tensor (n + 1 + k)).map (G.tensor (n + k)) (G.link (Nat.add_right_comm n 1 k))
      (F.sourceOp (n + 1) i u b) = F.sourceOp n i ((B.p i (Nat.le_succ n)).comp u) b := by
  have h := (F.W (n + 1)).insert_compat (A.expanded (n + 1) i) (G.tensor (n + 1 + k))
    (F.W n) (A.expanded n i) (G.tensor (n + k)) (F.right (n + 1) i) (F.right n i)
    (F.p n) (P.p n i) (G.link (Nat.add_right_comm n 1 k)) (F.right_compat n i)
    (A.expand (n + 1) i u)
  rw [expand_compat (A := A) n i u] at h
  rw [F.sourceOp_apply, F.sourceOp_apply, ← F.source_compat n b]
  exact DFunLike.congr_fun h (F.source (n + 1) b)

private theorem blocksOp_link (n : ℕ) (x : B.X (n + 1 + k)) (b : G.B) :
    blocksOp L G (n + k) (B.down (Nat.add_le_add_right (Nat.le_succ n) k) x) b =
      (G.tensor (n + 1 + k)).map (G.tensor (n + k)) (G.link (Nat.add_right_comm n 1 k))
        (blocksOp L G (n + 1 + k) x b) := by
  have h := G.op_link (Nat.add_right_comm n 1 k) (Nat.add_le_add_right (Nat.le_succ n) k) x
  exact DFunLike.congr_fun h b

/-- Both insertion terms commute with the adjacent transition with their original signs. -/
theorem col_compat (n : ℕ) (i : B.I) (u : B.Block (n + 1) i) :
    B.down (Nat.add_le_add_right (Nat.le_succ n) k) (F.col (n + 1) i u) =
      F.col n i ((B.p i (Nat.le_succ n)).comp u) := by
  apply (blocksOp L G (n + k)).injective
  apply ContinuousLinearMap.ext
  intro b
  rw [blocksOp_link (L := L) (G := G) (k := k) n, F.op_col, F.op_col,
    map_sub, map_smul, map_smul, F.targetOp_compat, F.sourceOp_compat]

end Component
end HomDescent
