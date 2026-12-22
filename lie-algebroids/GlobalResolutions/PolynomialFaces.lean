module

public import GlobalResolutions.PolynomialForm
public import GlobalResolutions.SimplexSupport
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Polynomial forms on affine faces

The form of a face is determined by evaluation at its points on tuples of
tangent vectors. In particular the barycentric relations on functions
and on one-forms hold before any comparison of different faces.
-/

noncomputable section

namespace GlobalResolutions.Poly

variable {ι : Type} [Fintype ι] {S T U : Finset ι} {p : ℕ}

/-- The subspace of ambient polynomial forms with zero trace on the face. -/
def faceKernel (S : Finset ι) (p : ℕ) :
    @Submodule ℝ (Ambient ι p) (inferInstance : Ring ℝ).toSemiring
      (inferInstance : AddCommGroup (Ambient ι p)).toAddCommMonoid inferInstance where
  carrier := {ω | Vanishes S ω.val}
  zero_mem' := by intro x hx v hv; rfl
  add_mem' {ω η} hω hη := by
    intro x hx v hv
    change ω.val x v + η.val x v = 0
    rw [hω x hx v hv, hη x hx v hv, zero_add]
  smul_mem' a ω hω := by
    intro x hx v hv
    change a • ω.val x v = 0
    rw [hω x hx v hv, smul_zero]

/-- Polynomial forms on the affine span of S. -/
abbrev Form (S : Finset ι) (p : ℕ) := Ambient ι p ⧸ faceKernel S p

/-- The trace of an ambient form on a face. -/
def trace (S : Finset ι) (p : ℕ) : Ambient ι p →ₗ[ℝ] Form S p :=
  (faceKernel S p).mkQ

theorem trace_surjective (S : Finset ι) (p : ℕ) :
    Function.Surjective (trace S p) :=
  (faceKernel S p).mkQ_surjective

theorem trace_zero_iff (S : Finset ι) (ω : Ambient ι p) :
    trace S p ω = 0 ↔ Vanishes S ω.val :=
  Submodule.Quotient.mk_eq_zero (R := ℝ) (M := Ambient ι p) (faceKernel S p)

theorem trace_eq_iff (S : Finset ι) (ω η : Ambient ι p) :
    trace S p ω = trace S p η ↔
      ∀ x, Point S x → ∀ v : Fin p → ι → ℝ, (∀ i, Tangent S (v i)) → ω.val x v = η.val x v := by
  rw [← sub_eq_zero, ← map_sub, trace_zero_iff]
  exact ⟨fun h x hx v hv => sub_eq_zero.mp (h x hx v hv),
    fun h x hx v hv => sub_eq_zero.mpr (h x hx v hv)⟩

/-- Restrict an intrinsic form to a smaller face. -/
def restrict (h : S ⊆ T) (p : ℕ) : Form T p →ₗ[ℝ] Form S p :=
  (faceKernel T p).mapQ (faceKernel S p) LinearMap.id
    (fun {_} hω => Vanishes.mono hω h)

@[simp] theorem restrict_trace (h : S ⊆ T) (ω : Ambient ι p) :
    restrict h p (trace T p ω) = trace S p ω := rfl

@[simp] theorem restrict_self (h : S ⊆ S) (ω : Form S p) : restrict h p ω = ω := by
  obtain ⟨ω, rfl⟩ := trace_surjective S p ω
  rfl

theorem restrict_restrict (h : S ⊆ T) (k : T ⊆ U) (ω : Form U p) :
    restrict h p (restrict k p ω) = restrict (h.trans k) p ω := by
  obtain ⟨ω, rfl⟩ := trace_surjective U p ω
  rfl

instance form_empty (ι : Type) [Fintype ι] (p : ℕ) : Subsingleton (Form (∅ : Finset ι) p) := by
  constructor
  intro a b
  obtain ⟨ω, rfl⟩ := trace_surjective _ _ a
  obtain ⟨η, rfl⟩ := trace_surjective _ _ b
  exact (trace_eq_iff _ _ _).mpr fun _ hx => hx.empty.elim

end GlobalResolutions.Poly
