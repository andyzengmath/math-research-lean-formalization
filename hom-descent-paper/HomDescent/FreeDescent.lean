module

public import HomDescent.ScaleFamily
public import HomDescent.Application

/-!
# Hom comparison and same-level descent for smooth free modules

The comparison map is the balanced extension on every homogeneous
operator. The comparison and all four presentations for descent are
constructed at the specified absolute level from one set of estimates.
-/

@[expose] public section

noncomputable section
namespace HomDescent

/-- A free pair uses the identity retraction in its own generator coordinates. -/
def CochainRetract.identity {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (C : Cochain E) : CochainRetract C C where
  incl := ContinuousLinearMap.id ℂ E
  retr := ContinuousLinearMap.id ℂ E
  incl_degree i _ h := by rw [add_zero]; exact h
  retr_degree i _ h := by rw [add_zero]; exact h
  incl_chain _ := rfl
  retr_chain _ := rfl
  split _ := rfl

namespace FormScale.Estimates

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  {D : Curved.Coefficients A} {b N : ℕ} {F : FormScale D b N} (H : F.Estimates)

/-- The canonical Hom projection at absolute level b + N + n. -/
def projection (n : ℕ) := (H.extension n).projection (fun U V ↦ H.continuous_change U V n)

variable (U V : F.FreeObject)

theorem projection_apply (n : ℕ) (x : H.smooth.E U V) :
    (H.projection n).proj U V x = (H.freeTower U V).tower.eval n x :=
  H.change_eq U V n x

def presentation (n : ℕ) :
    Presentation b N (b + N + n) (H.smooth.cochain U V) ((H.completed n).cochain U V)
      ((H.projection n).proj U V) where
  coefficients := (H.freeTower U V).A
  base := rfl
  topForm := rfl
  offset := n
  level := rfl
  smoothers := (H.freeTower U V).smoothers
  hom := (H.freeTower U V).L.differential
  forms := (H.freeTower U V).connection.terms.insertions.formDegree
  bound := rfl
  smooth := CochainRetract.identity _
  completed := CochainRetract.identity _
  incl_natural x := (H.projection_apply U V n x).symm
  retr_natural := H.projection_apply U V n

/-- Theorem 2.3 for a free pair, including the initial level. -/
def comparison (j : ℕ) (hj : b + N ≤ j) :
    Comparison (H.smooth.cochain U V) ((H.completed (j - (b + N))).cochain U V)
      ((H.projection (j - (b + N))).proj U V) := by
  let n := j - (b + N)
  have p : Presentation b N j (H.smooth.cochain U V) ((H.completed n).cochain U V)
      ((H.projection n).proj U V) := by
    have h := H.presentation U V n
    rw [show b + N + n = j from Nat.add_sub_of_le hj] at h
    exact h
  exact p.compare

/-- Corollary 2.4 for free modules. A single smooth equivalence recovers both
completed classes under the canonical balanced extension at the supplied level. -/
theorem descent (j : ℕ) (hj : b + N ≤ j)
    (e : Curved.ModuleHomotopyEquiv ((H.completed (j - (b + N))).conn U)
      ((H.completed (j - (b + N))).conn V)) :
    ∃ l : Curved.ModuleHomotopyEquiv (H.smooth.conn U) (H.smooth.conn V),
      Curved.Recovers ((H.completed (j - (b + N))).conn U) ((H.completed (j - (b + N))).conn V)
        e.f.val ((H.extension (j - (b + N))).extend U V l.f).val ∧
      Curved.Recovers ((H.completed (j - (b + N))).conn V) ((H.completed (j - (b + N))).conn U)
        e.g.val ((H.extension (j - (b + N))).extend V U l.g).val := by
  let n := j - (b + N)
  have present (X Y : F.FreeObject) : Presentation b N j
      (H.smooth.cochain X Y) ((H.completed n).cochain X Y) ((H.projection n).proj X Y) := by
    have h := H.presentation X Y n
    rw [show b + N + n = j from Nat.add_sub_of_le hj] at h
    exact h
  exact (H.extension n).descent (fun X Y ↦ H.continuous_change X Y n)
    (present U V) (present V U) (present U U) (present V V) e

end FormScale.Estimates
end HomDescent
