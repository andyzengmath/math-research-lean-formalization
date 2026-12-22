module

public import CohesiveK.Heart

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Bounded cubic cohesive modules

A single finite-dimensional vector space carries the entire coefficient grading. The
projections separate its homogeneous pieces. Write S for the grading sign. On coefficient
vectors we use D(v) = δ(v) + S(X(v)) x + Y(v) x². The operator X commutes with δ and
is idempotent up to the homotopy Y. The proofs below check the total differential and
the right Leibniz rule on arbitrary forms.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic

open Function Module LinearMap

universe u

/-- The three form components of a flat ℤ-connection, with the one-form sign removed.
The support is any finite bound on the nonzero coefficient degrees. -/
structure Twist (k : Type u) [Field k] where
  V : Type u
  [group : AddCommGroup V]
  [space : Module k V]
  [finite : FiniteDimensional k V]
  piece : ℤ → Submodule k V
  support : Finset ℤ
  bounded : ∀ i, i ∉ support → piece i = ⊥
  spans : ∀ p : Submodule k V, (∀ i, piece i ≤ p) → p = ⊤
  proj : ℤ → Module.End k V
  proj_on : ∀ i j v, v ∈ piece j → proj i v = if j = i then v else 0
  sign : Module.End k V
  sign_on : ∀ i v, v ∈ piece i → sign v = (-1 : k) ^ i • v
  δ : Module.End k V
  X : Module.End k V
  Y : Module.End k V
  δ_mem : ∀ i v, v ∈ piece i → δ v ∈ piece (i + 1)
  X_mem : ∀ i v, v ∈ piece i → X v ∈ piece i
  Y_mem : ∀ i v, v ∈ piece i → Y v ∈ piece (i - 1)
  δ_sq : ∀ v, δ (δ v) = 0
  horizontal : ∀ v, δ (X v) = X (δ v)
  curvature : ∀ v, δ (Y v) + Y (δ v) = X v - X (X v)

attribute [instance] Twist.group Twist.space Twist.finite

namespace Twist

variable {k : Type u} [Field k] {A B C : Twist k}

/-- Homogeneous vectors suffice for checking an equality of linear maps. -/
theorem on_pieces (A : Twist k) {W : Type*} [AddCommGroup W] [Module k W]
    {f g : A.V →ₗ[k] W} (h : ∀ i v, v ∈ A.piece i → f v = g v) : f = g := by
  have eq := A.spans (f.eqLocus g) (fun i v hv ↦ mem_eqLocus.mpr (h i v hv))
  exact LinearMap.ext fun v ↦ mem_eqLocus.mp (Submodule.eq_top_iff'.mp eq v)

/-- The parity switch on moving up a degree, including negative degrees. -/
theorem sign_succ (k : Type*) [Field k] (n : ℤ) :
    (-1 : k) ^ (n + 1) = -((-1 : k) ^ n) := by
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  simp

theorem sign_sq (A : Twist k) (v : A.V) : A.sign (A.sign v) = v := by
  have e : A.sign.comp A.sign = LinearMap.id := by
    apply A.on_pieces
    intro i u hu
    have h : (-1 : k) ^ i * (-1 : k) ^ i = 1 := by
      rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
    simp [A.sign_on i u hu, smul_smul, h]
  exact DFunLike.congr_fun e v

theorem sign_δ (A : Twist k) (v : A.V) : A.sign (A.δ v) = -A.δ (A.sign v) := by
  have e : A.sign.comp A.δ = -(A.δ.comp A.sign) := by
    apply A.on_pieces
    intro i u hu
    simp [A.sign_on _ _ (A.δ_mem i u hu), A.sign_on i u hu, sign_succ]
  exact DFunLike.congr_fun e v

theorem sign_X (A : Twist k) (v : A.V) : A.sign (A.X v) = A.X (A.sign v) := by
  have e : A.sign.comp A.X = A.X.comp A.sign := by
    apply A.on_pieces
    intro i u hu
    simp [A.sign_on _ _ (A.X_mem i u hu), A.sign_on i u hu]
  exact DFunLike.congr_fun e v

/-- Extension of the three components by the signed Leibniz rule. -/
def total (A : Twist k) : Module.End k (Forms A.V) where
  toFun v := (A.δ v.1, A.sign (A.X v.1) + A.δ v.2.1,
    A.Y v.1 + A.sign (A.X v.2.1 - v.2.1) + A.δ v.2.2)
  map_add' v w := by ext <;> simp <;> abel
  map_smul' c v := by ext <;> simp [smul_add, smul_sub]

/-- Total degree n consists of the pieces Eⁿ, Eⁿ⁻¹ x and Eⁿ⁻² x². -/
def InDegree (A : Twist k) (n : ℤ) (v : Forms A.V) : Prop :=
  v.1 ∈ A.piece n ∧ v.2.1 ∈ A.piece (n - 1) ∧ v.2.2 ∈ A.piece (n - 2)

theorem sign_mem {A : Twist k} {n : ℤ} {v : A.V} (hv : v ∈ A.piece n) :
    A.sign v ∈ A.piece n := by
  rw [A.sign_on _ _ hv]
  exact Submodule.smul_mem _ _ hv

theorem total_degree (A : Twist k) (n : ℤ) (v : Forms A.V) (h : A.InDegree n v) :
    A.InDegree (n + 1) (A.total v) := by
  have h₁ := A.δ_mem _ _ h.2.1
  have h₂ := A.δ_mem _ _ h.2.2
  rw [sub_add_cancel] at h₁
  rw [show n - 2 + 1 = n - 1 by omega] at h₂
  refine ⟨A.δ_mem _ _ h.1, ?_, ?_⟩
  · rw [add_sub_cancel_right]
    exact add_mem (sign_mem (A.X_mem _ _ h.1)) h₁
  · rw [show n + 1 - 2 = n - 1 by omega]
    exact add_mem (add_mem (A.Y_mem _ _ h.1)
      (sign_mem (sub_mem (A.X_mem _ _ h.2.1) h.2.1))) h₂

theorem leibniz (A : Twist k) (v : Forms A.V) (a : Forms k) :
    A.total (act v a) = act (A.total v) a +
      act (A.sign v.1, -A.sign v.2.1, A.sign v.2.2) (d a) := by
  ext <;> simp [total, act, d] <;> module

theorem total_sq (A : Twist k) (v : Forms A.V) : A.total (A.total v) = 0 := by
  have eq (u : A.V) : A.δ (A.sign u) = -A.sign (A.δ u) := by rw [sign_δ, neg_neg]
  ext <;> simp [total, A.δ_sq, eq, A.horizontal, ← A.sign_X, A.sign_sq]
  rw [eq_sub_of_add_eq (A.curvature v.1)]
  abel

/-- Closed degree-zero maps whose positive form components vanish. -/
structure Strict (A B : Twist k) (f : A.V →ₗ[k] B.V) : Prop where
  graded : ∀ i v, v ∈ A.piece i → f v ∈ B.piece i
  δ : ∀ v, B.δ (f v) = f (A.δ v)
  X : ∀ v, B.X (f v) = f (A.X v)
  Y : ∀ v, B.Y (f v) = f (A.Y v)

namespace Strict

variable {f : A.V →ₗ[k] B.V} (h : Strict A B f)

include h

theorem sign (v : A.V) : B.sign (f v) = f (A.sign v) := by
  have e : B.sign.comp f = f.comp A.sign := by
    apply A.on_pieces
    intro i u hu
    simp [B.sign_on _ _ (h.graded i u hu), A.sign_on i u hu]
  exact DFunLike.congr_fun e v

theorem proj (i : ℤ) (v : A.V) : B.proj i (f v) = f (A.proj i v) := by
  have e : (B.proj i).comp f = f.comp (A.proj i) := by
    apply A.on_pieces
    intro j u hu
    change B.proj i (f u) = f (A.proj i u)
    rw [B.proj_on i _ _ (h.graded j u hu), A.proj_on i _ _ hu]
    split <;> simp
  exact DFunLike.congr_fun e v

theorem closed (v : Forms A.V) : B.total (extend f v) = extend f (A.total v) := by
  simp [total, extend, h.δ, h.X, h.Y, h.sign]

end Strict

/-- Short exact sequences with strict maps. -/
def ShortExact (A B C : Twist k) : Prop :=
  ∃ (i : A.V →ₗ[k] B.V) (p : B.V →ₗ[k] C.V),
    Strict A B i ∧ Strict B C p ∧ Injective i ∧ Exact i p ∧ Surjective p

/-- Acyclicity of the coefficient complex, tested on the direct sum of its degrees. -/
def Acyclic (A : Twist k) : Prop := ∀ v, A.δ v = 0 → ∃ w, A.δ w = v

/-- Additivity for strict sequences, with coefficient-acyclic objects killed. -/
def relations (k : Type u) [Field k] : Relations (Twist k) where
  sequence := ShortExact
  null := Acyclic

abbrev K₀ (k : Type u) [Field k] := (relations k).K₀

abbrev cls (A : Twist k) : K₀ k := (relations k).cls A

theorem ShortExact.add (h : ShortExact A B C) : cls B = cls A + cls C :=
  (relations k).additivity h

theorem Acyclic.vanish (h : Acyclic A) : cls A = 0 := (relations k).vanish h

end Twist

end CohesiveK.Cubic
