module

public import GlobalResolutions.BarEdgeEquations
public import GlobalResolutions.ObjectSubinterval

@[expose] public section

/-!
# Object transport on edges of a parent simplex

For any selected edge, the forward coefficient uses the affine tangent of
that edge. In a common matrix frame the identity on the other summands
completes the object edge to the inverse of the forward solution.
-/

open Set
open GlobalResolutions.Cohesive
open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k l : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Positive unit tangent on the chosen edge of the fixed parent simplex. -/
def Face.connection (e : Face p 1) (g : Forms E A p) (x : E) : ℝ → A :=
  edgeCoefficient (fun _ => e.pull g) x

theorem Face.connection_apply (e : Face p 1) (g : Forms E A p) (x : E) (s : ℝ) :
    e.connection g x s = g ((1 : Fin 2).castLE (Nat.succ_le_succ e.dim_le))
      (x, e.map (fun _ => s)) (fun _ => e.linear 1) :=
  e.pull_apply g 1 x _ (fun _ => 1)

section Regularity

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E} {g : Forms E A p} (hf : SmoothForms P g) (hx : x ∈ P)

include hf hx

/-- Differentiate in the scalar edge coordinate, holding the external
parameter fixed. Local extensions suffice at the two endpoints. -/
theorem SmoothForms.connection (e : Face p 1) :
    ContDiffOn ℝ ∞ (e.connection g x) (Icc 0 1) := by
  let line (s : ℝ) : Times 1 := fun _ => s
  have hline : ContDiff ℝ ∞ line := contDiff_pi.mpr fun _ => contDiff_id
  have hm : MapsTo line (Icc 0 1) (ordered 1) :=
    fun _ hs => ⟨fun _ _ => hs, fun _ _ _ => le_rfl⟩
  intro t ht
  have h := ((hf.pull e) 1).contDiffWithinAt hx (hm ht)
  let ev := ContinuousAlternatingMap.apply ℝ (Times 1) A (fun _ : Fin 1 => 1)
  exact ev.contDiff.comp_contDiffWithinAt (h.comp t hline.contDiffWithinAt hm)

theorem SmoothForms.connection_estimate [CompleteSpace A] (m : Fin 0 → ℤ) (e : Face p 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ‖objectValue m (subinterval (fun _ => e.pull g) a b) x -
        (1 + (b - a) • e.connection g x a)‖ ≤ C * |b - a| ^ 2 :=
  objectValue_subinterval_bound m _ x ((hf.connection hx e).of_le (by simp))

end Regularity

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]
    (obj : n → Fin (l + 1)) (path : Fin (k + 1) → Fin (l + 1))
    (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) (a : Fin (k + 1)) (e : Face p 1)

/-- On a proper summand, the ambient object series differs from the object
cochain by the identity of the complementary summands. -/
theorem objectCochain_edge_completion
    (hK : ContinuousOn (e.connection (f (.inl a)) x) (Icc 0 1)) :
    1 + ((objectCochain obj path f x a).val 1 e.simplex - projector obj (path a)) =
      objectValue (Fin.elim0 : Fin 0 → ℤ) (fun _ => e.pull (f (.inl a))) x := by
  rw [objectCochain_apply, ite_eq_left rfl, add_sub_cancel_left,
    objectValue_edge_eq _ _ x hK]
  rfl

/-- The completed edge in the ambient frame equals inverse transport along
the actual restricted connection. This comparison precedes flatness. -/
theorem objectCochain_edge_inverse
    (hK : ContinuousOn (e.connection (f (.inl a)) x) (Icc 0 1)) {U : ℝ → Matrix n n ℝ}
    (hU : TransportOn (Icc 0 1) (e.connection (f (.inl a)) x) U) :
    1 + ((objectCochain obj path f x a).val 1 e.simplex - projector obj (path a)) =
      Ring.inverse (U 1) := by
  rw [objectCochain_edge_completion obj path f x a e hK]
  exact objectValue_edge_inverse _ _ _ hK hU

end Matrices

end GlobalResolutions.Kernel.Bar
