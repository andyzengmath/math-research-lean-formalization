module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial curves in real vector spaces

Build curves from scalar polynomial multiples of constant vectors and
finite addition. Constant linear maps, scalar multiplication and inner
products preserve polynomiality.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Polynomial Set

open scoped InnerProductSpace

def Scalar (f : ℝ → ℝ) : Prop := ∃ P : ℝ[X], ∀ t, f t = P.eval t

/-- Polynomiality with no initially specified degree bound. -/
inductive VectorPoly {E : Type} [AddCommGroup E] [Module ℝ E] : (ℝ → E) → Prop
  | term (P : ℝ[X]) (v : E) : VectorPoly (fun t ↦ P.eval t • v)
  | add {f g} (p : VectorPoly f) (q : VectorPoly g) : VectorPoly (fun t ↦ f t + g t)

variable {f g : ℝ → ℝ}

theorem Scalar.const (c : ℝ) : Scalar (fun _ ↦ c) := ⟨C c, by simp⟩

theorem Scalar.add (p : Scalar f) (q : Scalar g) : Scalar (fun t ↦ f t + g t) := by
  obtain ⟨P, u⟩ := p
  obtain ⟨Q, v⟩ := q
  exact ⟨P+Q, by simp [u, v]⟩

theorem Scalar.sub (p : Scalar f) (q : Scalar g) : Scalar (fun t ↦ f t - g t) := by
  obtain ⟨P, u⟩ := p
  obtain ⟨Q, v⟩ := q
  exact ⟨P-Q, by simp [u, v]⟩

theorem Scalar.mul (p : Scalar f) (q : Scalar g) : Scalar (fun t ↦ f t * g t) := by
  obtain ⟨P, u⟩ := p
  obtain ⟨Q, v⟩ := q
  exact ⟨P*Q, by simp [u, v]⟩

theorem Scalar.shift (z : ℝ) : Scalar (fun t ↦ t-z) := ⟨X-C z, by simp⟩

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {u : ℝ → E}

theorem Scalar.vector (p : Scalar f) (v : E) : VectorPoly (fun t ↦ f t • v) := by
  obtain ⟨P, eq⟩ := p
  simpa only [funext eq] using VectorPoly.term P v

theorem VectorPoly.const (v : E) : VectorPoly (fun _ ↦ v) := by
  simpa using VectorPoly.term (1 : ℝ[X]) v

theorem VectorPoly.map (p : VectorPoly u) (L : E →ₗ[ℝ] F) :
    VectorPoly (fun t ↦ L (u t)) := by
  induction p with
  | term P v => simpa only [map_smul] using VectorPoly.term P (L v)
  | add _ _ hl hr => simpa only [map_add] using hl.add hr

theorem VectorPoly.smul (p : VectorPoly u) (q : Scalar f) :
    VectorPoly (fun t ↦ f t • u t) := by
  obtain ⟨P, eq⟩ := q
  induction p with
  | term Q v => simpa only [eq, smul_smul, eval_mul] using VectorPoly.term (P*Q) v
  | add _ _ hl hr => simpa only [smul_add] using hl.add hr

theorem VectorPoly.test (p : VectorPoly u) (L : E →ₗ[ℝ] ℝ) : Scalar (fun t ↦ L (u t)) := by
  induction p with
  | term P v => exact ⟨P * C (L v), by simp⟩
  | add _ _ hl hr => simpa only [map_add] using hl.add hr

end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : ℝ → E}

theorem VectorPoly.inner (p : VectorPoly u) (q : VectorPoly v) :
    Scalar (fun t ↦ ⟪u t, v t⟫_ℝ) := by
  induction p with
  | term P w =>
    have h : Scalar (fun t ↦ ⟪w, v t⟫_ℝ) := q.test (innerSL ℝ w).toLinearMap
    simpa only [real_inner_smul_left] using (Scalar.mul ⟨P, fun _ ↦ rfl⟩ h)
  | add _ _ hl hr => simpa only [inner_add_left] using hl.add hr

theorem ext_eval {P Q : ℝ[X]} (h : ∀ t : ℝ, P.eval t = Q.eval t) : P = Q := by
  apply eq_of_infinite_eval_eq
  exact infinite_univ.mono fun t _ ↦ h t

end Submersion.Factorization.GramJets
