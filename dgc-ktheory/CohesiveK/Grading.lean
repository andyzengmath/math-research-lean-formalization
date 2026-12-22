module

public import CohesiveK.Twist

import Mathlib.Tactic.Module

/-!
# Homogeneous components and scalar extension

Extracting a homogeneous part lets us choose linear splittings and contracting homotopies
before imposing the grading. All maps on forms are right-linear with the sign convention
of §2 of the manuscript.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {A B : Twist k}

/-- The projections exhibit the homogeneous summands of the total coefficient space. -/
theorem projection (A : Twist k) (i : ℤ) : IsProj (A.piece i) (A.proj i) := by
  constructor
  · have he : (A.piece i).comap (A.proj i) = ⊤ := by
      apply A.spans
      intro j v hv
      change A.proj i v ∈ A.piece i
      rw [A.proj_on i j _ hv]
      split
      · subst j
        exact hv
      · exact zero_mem _
    intro v
    exact Submodule.eq_top_iff'.mp he v
  · intro v hv
    simp [A.proj_on i i _ hv]

/-- A map of coefficient degree e. -/
def Degree (A B : Twist k) (e : ℤ) (f : A.V →ₗ[k] B.V) : Prop :=
  ∀ i v, v ∈ A.piece i → f v ∈ B.piece (i + e)

/-- A map of total degree e. -/
def FormDegree (A B : Twist k) (e : ℤ) (f : Forms A.V →ₗ[k] Forms B.V) : Prop :=
  ∀ i v, A.InDegree i v → B.InDegree (i + e) (f v)

/-- The e-th homogeneous part of an arbitrary linear map. -/
def component (A B : Twist k) (e : ℤ) (f : A.V →ₗ[k] B.V) : A.V →ₗ[k] B.V :=
  ∑ i ∈ A.support, (B.proj (i + e)).comp (f.comp (A.proj i))

theorem component_on (A B : Twist k) (e : ℤ) (f : A.V →ₗ[k] B.V)
    {j : ℤ} {v : A.V} (h : v ∈ A.piece j) :
    component A B e f v = B.proj (j + e) (f v) := by
  unfold component
  rw [LinearMap.sum_apply]
  by_cases hj : j ∈ A.support
  · rw [Finset.sum_eq_single_of_mem j hj]
    · simp [A.proj_on j j v h]
    · intro i _ hi
      simp [A.proj_on i j v h, Ne.symm hi]
  · rw [A.bounded _ hj, Submodule.mem_bot] at h
    simp [h]

theorem component_degree (A B : Twist k) (e : ℤ) (f : A.V →ₗ[k] B.V) :
    Degree A B e (component A B e f) := by
  intro j v hv
  rw [component_on _ _ _ _ hv]
  exact (B.projection _).map_mem _

theorem δ_proj (A : Twist k) (n : ℤ) (v : A.V) :
    A.δ (A.proj n v) = A.proj (n + 1) (A.δ v) := by
  have he : A.δ.comp (A.proj n) = (A.proj (n + 1)).comp A.δ := by
    apply A.on_pieces
    intro j w hw
    change A.δ (A.proj n w) = A.proj (n + 1) (A.δ w)
    rw [A.proj_on n j w hw, A.proj_on _ _ _ (A.δ_mem j w hw)]
    by_cases h : j = n <;> simp [h]
  exact DFunLike.congr_fun he v

theorem Degree.sign {f : A.V →ₗ[k] B.V} {e : ℤ} (hf : Degree A B e f) (v : A.V) :
    B.sign (f v) = (-1 : k) ^ e • f (A.sign v) := by
  have h : B.sign.comp f = (-1 : k) ^ e • f.comp A.sign := by
    apply A.on_pieces
    intro i w hw
    simp [B.sign_on _ _ (hf i w hw), A.sign_on i w hw, smul_smul,
      zpow_add₀ (show (-1 : k) ≠ 0 by simp), mul_comm]
  exact DFunLike.congr_fun h v

theorem Strict.degree {f : A.V →ₗ[k] B.V} (h : Strict A B f) : Degree A B 0 f := by
  intro i v hv
  rw [add_zero]
  exact h.graded i v hv

/-- Grading sign on the tensor product, including the parity of the form. -/
def formSign (A : Twist k) (v : Forms A.V) : Forms A.V :=
  (A.sign v.1, -A.sign v.2.1, A.sign v.2.2)

theorem signed_rule (A : Twist k) (v : Forms A.V) (a : Forms k) :
    A.total (act v a) = act (A.total v) a + act (A.formSign v) (d a) :=
  A.leibniz v a

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

/-- Degree-independent right A-linearity as used by Block. -/
def RightLinear (F : Forms V →ₗ[k] Forms W) : Prop :=
  ∀ v (a : Forms k), F (act v a) = act (F v) a

/-- Tensor the coefficient map with the identity on forms. -/
def liftMap (f : V →ₗ[k] W) : Forms V →ₗ[k] Forms W := f.prodMap (f.prodMap f)

theorem liftMap_apply (f : V →ₗ[k] W) (v : Forms V) :
    liftMap f v = (f v.1, f v.2.1, f v.2.2) := rfl

theorem lift_right (f : V →ₗ[k] W) : RightLinear (liftMap f) := by
  intro v a
  simp [liftMap_apply, act]

theorem Degree.lift {f : A.V →ₗ[k] B.V} {e : ℤ} (hf : Degree A B e f) :
    FormDegree A B e (liftMap f) := by
  intro i v hv
  rw [InDegree]
  rw [show i + e - 1 = i - 1 + e by omega, show i + e - 2 = i - 2 + e by omega]
  exact ⟨hf _ _ hv.1, hf _ _ hv.2.1, hf _ _ hv.2.2⟩

theorem Degree.lift_sign {f : A.V →ₗ[k] B.V} {e : ℤ} (hf : Degree A B e f) (v : Forms A.V) :
    B.formSign (liftMap f v) = (-1 : k) ^ e • liftMap f (A.formSign v) := by
  ext <;> simp [formSign, liftMap_apply, hf.sign]

theorem strict_iff {f : A.V →ₗ[k] B.V} (hf : Degree A B 0 f) :
    Strict A B f ↔ ∀ v, B.total (liftMap f v) = liftMap f (A.total v) := by
  refine ⟨fun h ↦ h.closed, fun eq ↦ ?_⟩
  have h (v : A.V) := eq (v, 0, 0)
  simp [total, liftMap_apply] at h
  refine ⟨fun i v hv ↦ by simpa using hf i v hv, fun v ↦ (h v).1, ?_,
    fun v ↦ (h v).2.2⟩
  intro v
  have hs : B.sign (B.X (f v)) = B.sign (f (A.X v)) := by
    simpa [hf.sign] using (h v).2.1
  exact (show LeftInverse B.sign B.sign from B.sign_sq).injective hs

end CohesiveK.Cubic.Twist
