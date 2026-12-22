module

public import HomDescent.GeneratorComponents

/-!
# The two orders of multiplication for a connection entry

Form q enters at index b + (N - q) + n. At tower level n + k this is
precisely the index of form q + k, provided it occurs. The coefficient
of the connection is available at the stronger index b + N + n.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} {F : FormScale D b N}

namespace AlgebraBounds

variable (B : F.AlgebraBounds) (n : ℕ) (q k : Fin (N + 1))

/-- Input coefficient followed by connection coefficient. -/
def left : (F.fiber q.val (F.index n q.val)).E →L[ℂ] (F.raw k n).E →L[ℂ] F.V (n + k.val) :=
  B.lifted (n + k.val) q.val k.val (F.index n q.val) (b + N + n) (by unfold index; omega)

/-- Connection coefficient followed by input coefficient. -/
def right : (F.raw k n).E →L[ℂ] (F.fiber q.val (F.index n q.val)).E →L[ℂ] F.V (n + k.val) :=
  B.lifted (n + k.val) k.val q.val (b + N + n) (F.index n q.val) (by unfold index; omega)

theorem left_grade (a : (F.fiber q.val (F.index n q.val)).E) (w : (F.raw k n).E) :
    B.left n q k a w ∈ F.grade (n + k.val) (↑(q.val + k.val) : ℤ) := by
  unfold left
  exact B.lifted_grade _ _ _ _ _ _ a w

theorem right_grade (w : (F.raw k n).E) (a : (F.fiber q.val (F.index n q.val)).E) :
    B.right n q k w a ∈ F.grade (n + k.val) (↑(q.val + k.val) : ℤ) := by
  rw [Nat.add_comm q.val k.val]
  unfold right
  exact B.lifted_grade _ _ _ _ _ _ w a

theorem left_compat (a : (F.fiber q.val (F.index (n + 1) q.val)).E)
    (w : (F.raw k (n + 1)).E) :
    F.down (Nat.add_le_add_right (Nat.le_succ n) k.val) (B.left (n + 1) q k a w) =
      B.left n q k (F.restrict q.val (show F.index n q.val ≤ F.index (n + 1) q.val from
          Nat.add_le_add_left (Nat.le_succ n) _) a)
        (F.rawStep k n w) := by
  unfold left rawStep
  apply B.lifted_compat

theorem right_compat (w : (F.raw k (n + 1)).E)
    (a : (F.fiber q.val (F.index (n + 1) q.val)).E) :
    F.down (Nat.add_le_add_right (Nat.le_succ n) k.val) (B.right (n + 1) q k w a) =
      B.right n q k (F.rawStep k n w)
        (F.restrict q.val (show F.index n q.val ≤ F.index (n + 1) q.val from
          Nat.add_le_add_left (Nat.le_succ n) _) a) := by
  unfold right rawStep
  apply B.lifted_compat

theorem left_drop (a : (F.fiber q.val (F.index n q.val)).E) (w : (F.raw k n).E) :
    F.down (Nat.le_add_right n k.val) (B.left n q k a w) =
      B.mul n (Pi.single q a) (F.rawIn k n w) := by
  rw [← F.insert_entry n q a]
  unfold left rawIn
  apply B.lifted_drop

theorem right_drop (w : (F.raw k n).E) (a : (F.fiber q.val (F.index n q.val)).E) :
    F.down (Nat.le_add_right n k.val) (B.right n q k w a) =
      B.mul n (F.rawIn k n w) (Pi.single q a) := by
  rw [← F.insert_entry n q a]
  unfold right rawIn
  apply B.lifted_drop

end AlgebraBounds
end HomDescent.FormScale
