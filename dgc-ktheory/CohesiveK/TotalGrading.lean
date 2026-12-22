module

public import CohesiveK.Total

/-!
# The grading on the extended module

The summand with form label a in total degree n has coefficient degree
n − 1 − drop(a). Tests on the basis apply to arbitrary forms because each
algebraic tensor has finite support.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} (E : Bounded A)

abbrev Space := E.V × (E.V ⊗[k] A.P)

/-- Total homogeneous summand, including the coefficient part. -/
def piece (n : ℤ) : Submodule k E.Space where
  carrier := {v | v.1 ∈ E.M.piece n ∧
    ∀ a, A.component a v.2 ∈ E.M.piece (n - 1 - A.drop a)}
  add_mem' := by
    intro x y hx hy
    refine ⟨add_mem hx.1 hy.1, fun a ↦ ?_⟩
    rw [Prod.snd_add, map_add]
    exact add_mem (hx.2 a) (hy.2 a)
  zero_mem' := ⟨zero_mem _, fun a ↦ by rw [Prod.snd_zero, map_zero]; exact zero_mem _⟩
  smul_mem' := by
    intro r x hx
    refine ⟨Submodule.smul_mem _ _ hx.1, fun a ↦ ?_⟩
    rw [Prod.smul_snd, map_smul]
    exact Submodule.smul_mem _ _ (hx.2 a)

theorem pure_mem {n : ℤ} {x : E.V} (hx : x ∈ E.M.piece n) :
    (x, 0) ∈ E.piece n :=
  ⟨hx, fun a ↦ by dsimp; rw [map_zero]; exact zero_mem _⟩

/-- A subspace containing each basis summand of z contains z. -/
theorem tensor_mem {V : Type*} [AddCommGroup V] [Module k V]
    (U : Submodule k (V ⊗[k] A.P)) (z : V ⊗[k] A.P)
    (h : ∀ a, A.component a z ⊗ₜ[k] A.b a ∈ U) : z ∈ U := by
  classical
  let b := equivFinsuppOfBasisRight (M := V) A.b
  have eq := b.symm_apply_apply z
  unfold b at eq
  rw [equivFinsuppOfBasisRight_symm_apply] at eq
  rw [← eq, Finsupp.sum]
  apply U.sum_mem
  intro a _
  rw [equivFinsuppOfBasisRight_apply]
  exact h a

theorem act_basis {n : ℤ} {x : E.Space} (hx : x ∈ E.piece n) (a : ι ⊕ J) :
    E.act x (A.b a) ∈ E.piece (n + 1 + A.drop a) := by
  classical
  refine ⟨zero_mem _, fun c ↦ ?_⟩
  change A.component c (x.1 ⊗ₜ[k] A.b a + A.right (A.b a) x.2) ∈ _
  rw [map_add, A.component_tmul]
  apply add_mem
  · by_cases e : a = c
    · subst c
      rw [show n + 1 + (A.drop a : ℤ) - 1 - A.drop a = n by omega]
      exact Submodule.smul_mem _ _ hx.1
    · simp [Basis.coord_apply, e]
  · let U := E.M.piece (n + 1 + (A.drop a : ℤ) - 1 - A.drop c)
    let f := (A.component c).comp (A.right (V := E.V) (A.b a))
    apply tensor_mem (A := A) (U.comap f) x.2
    intro b
    change A.component c (A.right (A.b a) (A.component b x.2 ⊗ₜ[k] A.b b)) ∈ U
    rw [A.right_tmul, A.component_tmul]
    by_cases hz : A.b.coord c (A.mul (A.b b) (A.b a)) = 0
    · rw [hz, zero_smul]
      exact zero_mem _
    have hc := A.mul_grade b a c hz
    unfold U
    rw [show n + 1 + (A.drop a : ℤ) - 1 - A.drop c = n - 1 - A.drop b by
      unfold Positive.drop
      omega]
    exact Submodule.smul_mem _ _ (hx.2 b)

/-- Check a linear map on coefficients and pure tensors of the prescribed total degree. -/
theorem by_components {W : Type*} [AddCommGroup W] [Module k W]
    {n : ℤ} (f : E.Space →ₗ[k] W) (U : Submodule k W)
    (coeff : ∀ x ∈ E.M.piece n, f (x, 0) ∈ U)
    (positive : ∀ a, ∀ x ∈ E.M.piece (n - 1 - A.drop a), f (0, x ⊗ₜ[k] A.b a) ∈ U)
    (v : E.Space) (hv : v ∈ E.piece n) : f v ∈ U := by
  have h : f (0, v.2) ∈ U :=
    tensor_mem (A := A) (U.comap (f.comp (inr k _ _))) v.2 (fun a ↦ positive a _ (hv.2 a))
  have e : (v.1, (0 : E.V ⊗[k] A.P)) + (0, v.2) = v := by simp
  rw [← e, map_add]
  exact U.add_mem (coeff _ hv.1) h

/-- The connection has degree one on all algebraic tensors. -/
theorem total_degree (n : ℤ) (v : E.Space) (hv : v ∈ E.piece n) :
    E.total v ∈ E.piece (n + 1) := by
  have pure (i : ℤ) (x : E.V) (hx : x ∈ E.M.piece i) : E.total (x, 0) ∈ E.piece (i + 1) := by
    rw [total_apply, map_zero, add_zero]
    refine ⟨E.M.δ_mem i _ hx, fun a ↦ ?_⟩
    rw [add_sub_cancel_right]
    exact E.degree a i x hx
  apply E.by_components E.total _ (pure n) _ v hv
  intro a x hx
  have he : (0, x ⊗ₜ[k] A.b a) = E.act (x, 0) (A.b a) := by simp [act]
  rw [he, E.leibniz]
  apply add_mem
  · have h := E.act_basis (pure _ x hx) a
    rwa [show n - 1 - (A.drop a : ℤ) + 1 + 1 + A.drop a = n + 1 by omega] at h
  · simp only [act, map_zero, add_zero]
    refine ⟨zero_mem _, fun c ↦ ?_⟩
    change A.component c (E.M.sign x ⊗ₜ[k] A.d (A.b a)) ∈ _
    rw [A.component_tmul]
    by_cases hz : A.b.coord c (A.d (A.b a)) = 0
    · rw [hz, zero_smul]
      exact zero_mem _
    have hc := A.d_grade a c hz
    rw [show n + 1 - 1 - (A.drop c : ℤ) = n - 1 - A.drop a by
      unfold Positive.drop
      omega]
    exact Submodule.smul_mem _ _ (Cubic.Twist.sign_mem hx)

end CohesiveK.Bounded
