module

public import GlobalResolutions.AffineCE
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar cohomology ring of the affine resolution

Take the actual subring of cycles and the ideal of differentials.
Restriction of the scalar coefficient to x = 0 induces the presentation
with the single relation y η. The primitives below are global smooth
polynomials and include degree one.
-/

noncomputable section

namespace GlobalResolutions.Affine

open Polynomial Exterior

private theorem neg_zero_ce : -(0 : CE) = 0 := neg_zero (G := CE)

def cycles : Subring CE where
  carrier := {u | Q u = 0}
  zero_mem' := map_zero Q
  one_mem' := by
    change Q 1 = 0
    simp [one_def, Q_def, minor, zero_def]
  add_mem' {u v} hu hv := (map_add Q u v).trans (by rw [show Q u = 0 from hu,
    show Q v = 0 from hv, add_zero])
  neg_mem' {u} hu := (map_neg Q u).trans (by rw [show Q u = 0 from hu, neg_zero_ce])
  mul_mem' {u v} hu hv := (Q_leibniz u v).trans (by rw [show Q u = 0 from hu,
    show Q v = 0 from hv, zero_mul, mul_zero, add_zero])

theorem closed (z : cycles) : Q z.1 = 0 := z.property

def boundaries : Ideal cycles where
  carrier := {z | ∃ u : CE, Q u = z.1}
  zero_mem' := ⟨0, map_zero Q⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, (map_add Q u v).trans (congrArg₂ (· + ·) hu hv)⟩
  smul_mem' := by
    rintro a b ⟨u, hu⟩
    refine ⟨parity a.1 * u, ?_⟩
    change Q (parity a.1 * u) = a.1 * b.1
    have hp : parity (0 : CE) = 0 := by simp [parity, zero_def]
    rw [Q_leibniz, Q_parity, closed, hp, neg_zero_ce, zero_mul, zero_add, parity_parity, hu]

instance : boundaries.IsTwoSided where
  mul_mem_of_left := by
    rintro a b ⟨u, hu⟩
    refine ⟨u * b.1, ?_⟩
    change Q (u * b.1) = a.1 * b.1
    rw [Q_leibniz, hu, closed, mul_zero, add_zero]

abbrev Cohomology := ↥cycles ⧸ boundaries

/-- The polynomial variable has degree two. -/
def relation : @Ideal Line[X] (inferInstance : CommRing Line[X]).toRing.toSemiring :=
  Ideal.span {C coordY * X}

def project : CE →+* (Line[X] ⧸ relation) :=
  (Ideal.Quotient.mk relation).comp (restrictY.comp scalarHom)

theorem project_apply (u : CE) :
    project u = Ideal.Quotient.mk relation (restrictY u.scalar) := rfl

@[simp] theorem project_Q (u : CE) : project (Q u) = 0 := by
  rw [project_apply, Ideal.Quotient.eq_zero_iff_mem, relation, Ideal.mem_span_singleton]
  refine ⟨-restrictY u.first, ?_⟩
  simp only [Q_def, minor, map_mul, map_sub, restrictY_C, axis_x, axis_y, map_zero, restrictY_X]
  ring

/-- The constant term of a closed scalar coefficient is independent of x.
This is what makes the x-divided difference itself divisible by η. -/
private theorem even_primitive {p q : A[X]} (hc : partialX p = X * q)
    (hz : restrictY p ∈ relation) :
    ∃ a b : A[X], X * minor a b = p ∧ partialX (minor a b) = q := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨s, hs⟩ := eta_dvd_divideX p q hc
  have hp : X * minor (-extendY r) s = p := by
    have hd := division_poly p
    rw [hs, hr, map_mul, map_mul, extendY_X, extendY_C, pull_coordY] at hd
    rw [sub_eq_iff_eq_add.mp hd]
    unfold minor
    ring
  refine ⟨-extendY r, s, hp, eta_injective ?_⟩
  change X * partialX (minor (-extendY r) s) = X * q
  rw [← hc, ← hp, partialX_mul, partialX_X, mul_zero, add_zero]

/-- Equality of the two kernels, with a primitive for both parity components. -/
theorem boundary_iff (z : cycles) : z ∈ boundaries ↔ project z.1 = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu, project_Q]
  · intro hz
    rw [project_apply, Ideal.Quotient.eq_zero_iff_mem] at hz
    obtain ⟨hodd, heven⟩ := (closed_iff _).mp (closed z)
    obtain ⟨a, b, hp, hq⟩ := even_primitive heven hz
    obtain ⟨c, h₁, h₂⟩ := syzygy_poly _ _ hodd
    obtain ⟨d, hd⟩ := partialX_surjective c
    refine ⟨⟨d, a, b, 0⟩, ?_⟩
    have hd' : partialX d - X * 0 = c := by
      rw [hd, mul_zero]
      exact sub_zero c
    exact Exterior.ext hp ((congrArg (C x * ·) hd').trans h₁.symm)
      ((congrArg (C y * ·) hd').trans h₂.symm) hq

/-- Lift a polynomial in η with smooth coefficients in y to a cycle. -/
def representative (p : Line[X]) : cycles :=
  ⟨⟨extendY p, 0, 0, 0⟩, (closed_iff _).mpr (by simp)⟩

@[simp] theorem project_representative (p : Line[X]) :
    project (representative p).1 = Ideal.Quotient.mk relation p := by
  rw [project_apply]
  change Ideal.Quotient.mk relation (restrictY (extendY p)) = _
  rw [restrictY_extendY]

theorem boundary_ker : boundaries = RingHom.ker (project.comp cycles.subtype) := by
  ext z
  exact boundary_iff z

theorem project_surjective : Function.Surjective (project.comp cycles.subtype) := by
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨representative p, project_representative p⟩

/-- Scalar cohomology, with the product induced by exterior multiplication. -/
def scalarCohomology : Cohomology ≃+* (Line[X] ⧸ relation) :=
  (Ideal.quotEquivOfEq boundary_ker).trans
    (RingHom.quotientKerEquivOfSurjective project_surjective)

theorem scalarCohomology_mk (z : cycles) :
    scalarCohomology (Ideal.Quotient.mk boundaries z) = project z.1 := by
  rw [scalarCohomology, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

theorem scalarCohomology_eta :
    scalarCohomology (Ideal.Quotient.mk boundaries ⟨η, Q_eta⟩) =
      Ideal.Quotient.mk relation X := by
  rw [scalarCohomology_mk, project_apply]
  exact congrArg (Ideal.Quotient.mk relation) restrictY_X

end GlobalResolutions.Affine
