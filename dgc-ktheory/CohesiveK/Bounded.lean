module

public import CohesiveK.Positive
public import CohesiveK.Coefficients

/-!
# Bounded point connections with arbitrary higher forms

Reuse the coefficient complexes of the existing package. Only the coefficient differential,
grading and sign of a complex enter the construction. All positive-form terms of the
connection are encoded by one tensor-valued map θ. No truncation of A is made.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}

/-- Action of the connection on the positive forms. -/
def Positive.onForms (A : Positive k ι J) (C : Cubic.Twist k)
    (θ : C.V →ₗ[k] C.V ⊗[k] A.P) : Module.End k (C.V ⊗[k] A.P) :=
  C.δ.rTensor A.P + TensorProduct.map C.sign A.d +
    ((TensorProduct.lift A.mul).lTensor C.V).comp
      ((TensorProduct.assoc k C.V A.P A.P).toLinearMap.comp (θ.rTensor A.P))

/-- The three terms in the Leibniz rule on a coefficient times a positive form. -/
theorem Positive.onForms_tmul (A : Positive k ι J) (C : Cubic.Twist k)
    (θ : C.V →ₗ[k] C.V ⊗[k] A.P) (x : C.V) (p : A.P) :
    A.onForms C θ (x ⊗ₜ[k] p) =
      C.δ x ⊗ₜ[k] p + C.sign x ⊗ₜ[k] A.d p + A.right p (θ x) := by
  have h (z : C.V ⊗[k] A.P) :
      (TensorProduct.lift A.mul).lTensor C.V
        (TensorProduct.assoc k C.V A.P A.P (z ⊗ₜ[k] p)) = A.right p z := by
    induction z with
    | tmul => simp
    | add _ _ hx hy => simp only [add_tmul, map_add, hx, hy]
  simp only [onForms, LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]

/-- The equation on coefficient vectors. The degree-zero square is part of C.
`Bounded.square_zero` proves that this suffices on the entire right module. -/
def Positive.Integrable (A : Positive k ι J) (C : Cubic.Twist k)
    (θ : C.V →ₗ[k] C.V ⊗[k] A.P) : Prop :=
  ∀ x, θ (C.δ x) + A.onForms C θ (θ x) = 0

/-- A cohesive module in a homogeneous basis of the positive forms. -/
structure Bounded (A : Positive k ι J) where
  C : Cubic.Twist.Complexes k
  θ : C.val.V →ₗ[k] C.val.V ⊗[k] A.P
  degree : ∀ a i x, x ∈ C.val.piece i →
    A.component a (θ x) ∈ C.val.piece (i - A.drop a)
  flat : A.Integrable C.val θ

namespace Bounded

variable {E F G : Bounded A}

abbrev M (E : Bounded A) := E.C.val
abbrev V (E : Bounded A) := E.M.V

/-- Form degree one with the sign of the coefficient degree removed. -/
def X (E : Bounded A) (i : ι) : Module.End k E.V :=
  E.M.sign.comp ((A.component (.inl i)).comp E.θ)

theorem X_apply (E : Bounded A) (i : ι) (x : E.V) :
    E.X i x = E.M.sign (A.component (.inl i) (E.θ x)) := rfl

theorem one_mem (E : Bounded A) (a : ι) (i : ℤ) (x : E.V) (hx : x ∈ E.M.piece i) :
    A.component (.inl a) (E.θ x) ∈ E.M.piece i := by
  simpa [Positive.drop, dropBy] using E.degree (.inl a) i x hx

theorem X_mem (E : Bounded A) (a : ι) (i : ℤ) (x : E.V) (hx : x ∈ E.M.piece i) :
    E.X a x ∈ E.M.piece i :=
  Cubic.Twist.sign_mem (E.one_mem a i x hx)

theorem one_onForms (E : Bounded A) (a : ι) (z : E.V ⊗[k] A.P) :
    A.component (.inl a) (A.onForms E.M E.θ z) = E.M.δ (A.component (.inl a) z) := by
  induction z with
  | tmul => simp [A.onForms_tmul, A.d_no_one, A.right_no_one]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Equation (4.1). Flatness forces the *normalized* one-form operators
to commute with the coefficient differential. -/
theorem horizontal (E : Bounded A) (a : ι) (x : E.V) :
    E.M.δ (E.X a x) = E.X a (E.M.δ x) := by
  have h := congrArg (A.component (.inl a)) (E.flat x)
  rw [map_add, E.one_onForms, map_zero] at h
  rw [X_apply, X_apply, eq_neg_of_add_eq_zero_left h, map_neg, E.M.sign_δ, neg_neg]

/-- Strict maps are graded maps of complexes commuting with every connection term. -/
structure Strict (E F : Bounded A) (f : E.V →ₗ[k] F.V) : Prop where
  chain : Cubic.Twist.Strict E.M F.M f
  positive : ∀ x, F.θ (f x) = f.rTensor A.P (E.θ x)

theorem chain {C D : Cubic.Twist.Complexes k} {f : C.val.V →ₗ[k] D.val.V}
    (hg : ∀ i x, x ∈ C.val.piece i → f x ∈ D.val.piece i)
    (hd : ∀ x, D.val.δ (f x) = f (C.val.δ x)) : Cubic.Twist.Strict C.val D.val f :=
  ⟨hg, hd, by intro x; rw [C.property.1, D.property.1]; simp,
    by intro x; rw [C.property.2, D.property.2]; simp⟩

theorem Strict.X {f : E.V →ₗ[k] F.V} (h : Strict E F f) (a : ι) (x : E.V) :
    F.X a (f x) = f (E.X a x) := by
  rw [X_apply, h.positive, A.component_map, h.chain.sign, X_apply]

/-- Naturality on positive forms, also used when constructing subquotients
before their flatness has been established. -/
theorem onForms_map {C D : Cubic.Twist k} {f : C.V →ₗ[k] D.V}
    {θ : C.V →ₗ[k] C.V ⊗[k] A.P} {η : D.V →ₗ[k] D.V ⊗[k] A.P}
    (hf : Cubic.Twist.Strict C D f) (ht : ∀ x, η (f x) = f.rTensor A.P (θ x))
    (z : C.V ⊗[k] A.P) :
    A.onForms D η (f.rTensor A.P z) = f.rTensor A.P (A.onForms C θ z) := by
  induction z with
  | tmul => simp only [rTensor_tmul, Positive.onForms_tmul, hf.δ, hf.sign, ht, A.right_map, map_add]
  | add _ _ hx hy => simp only [map_add, hx, hy]

theorem strict_iff {f : E.V →ₗ[k] F.V} (h : Cubic.Twist.Strict E.M F.M f) :
    Strict E F f ↔ ∀ a x, A.component a (F.θ (f x)) = f (A.component a (E.θ x)) := by
  refine ⟨fun e a x ↦ by rw [e.positive, A.component_map], fun e ↦ ⟨h, ?_⟩⟩
  intro x
  exact A.ext fun a ↦ (e a x).trans (A.component_map a f (E.θ x)).symm

/-- All strict short exact sequences on bounded coefficients. -/
def ShortExact (E F G : Bounded A) : Prop :=
  ∃ (i : E.V →ₗ[k] F.V) (p : F.V →ₗ[k] G.V),
    Strict E F i ∧ Strict F G p ∧ Injective i ∧ Exact i p ∧ Surjective p

theorem ShortExact.dim (h : ShortExact E F G) :
    finrank k F.V = finrank k E.V + finrank k G.V := by
  obtain ⟨_, _, _, _, i, e, p⟩ := h
  exact Cubic.dim_exact i e p

/-- The strict presentation with coefficient-acyclic objects killed. -/
def relations (A : Positive k ι J) : Relations (Bounded A) where
  sequence := ShortExact
  null E := E.M.Acyclic

abbrev K₀ (A : Positive k ι J) := (relations A).K₀
abbrev cls (E : Bounded A) : K₀ A := (relations A).cls E

theorem ShortExact.add (h : ShortExact E F G) : cls F = cls E + cls G :=
  (relations A).additivity h

theorem vanish (E : Bounded A) (h : E.M.Acyclic) : cls E = 0 :=
  (relations A).vanish h

end Bounded

end CohesiveK
