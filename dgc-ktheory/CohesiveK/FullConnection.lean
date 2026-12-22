module

public import CohesiveK.FormMaps

/-!
# Recovery from an arbitrary total differential

The initial object supplies only the graded carrier. Restrict a differential to
coefficient vectors, recover its zero and positive form parts, and reconstruct it
on the entire right module. In particular this construction applies to cone matrices.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E : Bounded A}

/-- The conditions of Definition 2.1 on any operator on this graded carrier. -/
structure Differential (E : Bounded A) (D : Module.End k E.Space) : Prop where
  degree : Degree E E 1 D
  leibniz : ∀ x p, D (E.act x p) = E.act (D x) p + E.act (E.parity x) (A.d p)
  square : ∀ v, D (D v) = 0

theorem differential (E : Bounded A) : Differential E E.total :=
  ⟨E.total_degree, E.signed_rule, E.square_zero⟩

/-- Positive coordinates of the restriction of D to the generators. -/
def positive (E : Bounded A) (D : Module.End k E.Space) :
    E.V →ₗ[k] E.V ⊗[k] A.P :=
  (snd k E.V _).comp (D.comp (inl k E.V _))

namespace Differential

variable {D : Module.End k E.Space} (h : Differential E D)

include h in
theorem constant_apply (v : E.Space) : (D v).1 = constant E E D v.1 := by
  have hz (z : E.V ⊗[k] A.P) : (D (0, z)).1 = 0 := by
    induction z with
    | tmul x a =>
      rw [show (0, x ⊗ₜ[k] a) = E.act (x, 0) a by simp [act], h.leibniz]
      exact zero_add _
    | add z w hz hw =>
      rw [show ((0 : E.V), z + w) = (0, z) + (0, w) by simp, map_add, Prod.fst_add, hz, hw,
        add_zero]
  obtain ⟨x, z⟩ := v
  change (D (x, z)).1 = (D (x, 0)).1
  conv_lhs => rw [show (x, z) = (x, 0) + (0, z) by simp, map_add, Prod.fst_add, hz, add_zero]

include h in
theorem constant_square (x : E.V) : constant E E D (constant E E D x) = 0 := by
  have eq := congrArg Prod.fst (h.square (x, 0))
  rw [h.constant_apply, h.constant_apply] at eq
  exact eq

/-- Change the coefficient differential and retain the original grading. -/
abbrev complex (h : Differential E D) : Cubic.Twist.Complexes k :=
  ⟨{ E.M with
      δ := constant E E D
      X := 0
      Y := 0
      δ_mem := fun i x hx ↦ (h.degree i _ (E.pure_mem hx)).1
      X_mem := fun _ _ _ ↦ zero_mem _
      Y_mem := fun _ _ _ ↦ zero_mem _
      δ_sq := h.constant_square
      horizontal := by intro x; simp
      curvature := by intro x; simp }, rfl, rfl⟩

theorem on_positive (z : E.V ⊗[k] A.P) :
    D (0, z) = (0, A.onForms h.complex.val (positive E D) z) := by
  induction z with
  | tmul x a =>
    rw [show (0, x ⊗ₜ[k] a) = E.act (x, 0) a by simp [act], h.leibniz,
      Positive.onForms_tmul]
    change (0, (D (x, 0)).1 ⊗ₜ[k] a + A.right a (D (x, 0)).2) +
        (0, E.M.sign x ⊗ₜ[k] A.d a + A.right (A.d a) (E.sign 0)) =
      (0, (D (x, 0)).1 ⊗ₜ[k] a + E.M.sign x ⊗ₜ[k] A.d a + A.right a (D (x, 0)).2)
    rw [map_zero, map_zero, add_zero, Prod.mk_add_mk, zero_add, add_right_comm]
  | add z w hz hw =>
    rw [show ((0 : E.V), z + w) = (0, z) + (0, w) by simp, map_add, hz, hw, map_add,
      Prod.mk_add_mk, zero_add]

theorem decompose (x : E.V) (z : E.V ⊗[k] A.P) :
    D (x, z) = (constant E E D x, positive E D x + A.onForms h.complex.val (positive E D) z) := by
  conv_lhs => rw [show (x, z) = (x, 0) + (0, z) by simp, map_add, h.on_positive]
  apply Prod.ext
  · exact add_zero _
  · rfl

theorem integrable : A.Integrable h.complex.val (positive E D) := by
  intro x
  have e : D (constant E E D x, positive E D x) = 0 := h.square (x, 0)
  rw [h.decompose] at e
  exact congrArg Prod.snd e

/-- The recovered object on exactly the original graded carrier. -/
abbrev recover (h : Differential E D) : Bounded A where
  C := h.complex
  θ := positive E D
  degree a i x hx := by
    have he := (h.degree i (x, 0) (E.pure_mem hx)).2 a
    rw [add_sub_cancel_right] at he
    exact he
  flat := h.integrable

/-- Every differential satisfying the signed rule is recovered on all forms. -/
theorem recover_total (h : Differential E D) : h.recover.total = D :=
  LinearMap.ext fun v ↦ (h.decompose v.1 v.2).symm

end Differential

end CohesiveK.Bounded
