module

public import GlobalResolutions.AffineCohomology

@[expose] public section

/-!
# Grading of the affine scalar comparison

The exterior factors 1, θ₁, θ₂, θ₁θ₂ contribute 0, 1, 1, 2
respectively. Each power of η adds twice its exponent.
-/

noncomputable section

namespace GlobalResolutions.Affine

open Polynomial Exterior

variable {R : Type*} [CommRing R] {n m i j : ℕ}

/-- The coefficient of each power of η has the indicated total degree
after including the exterior part of weight i. -/
def Weight (i n : ℕ) (p : R[X]) : Prop :=
  ∀ k, i + 2 * k ≠ n → p.coeff k = 0

namespace Weight

variable {p q : R[X]}

theorem zero : Weight i n (0 : R[X]) := fun _ _ => coeff_zero _

theorem add (hp : Weight i n p) (hq : Weight i n q) : Weight i n (p + q) := by
  intro k hk
  rw [coeff_add, hp k hk, hq k hk, add_zero]

theorem sub (hp : Weight i n p) (hq : Weight i n q) : Weight i n (p - q) := by
  intro k hk
  rw [coeff_sub, hp k hk, hq k hk, sub_zero]

theorem mul (hp : Weight i n p) (hq : Weight j m q) : Weight (i + j) (n + m) (p * q) := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  have e : a + b = k := Finset.mem_antidiagonal.mp hab
  change p.coeff a * q.coeff b = 0
  by_cases ha : i + 2 * a = n
  · rw [hq b (by omega), mul_zero]
  · rw [hp a ha, zero_mul]

theorem scalar (hp : Weight i n p) (r : R) : Weight i n (C r * p) := by
  intro k hk
  rw [coeff_C_mul, hp k hk, mul_zero]

theorem raise (hp : Weight i n p) : Weight (i + 1) (n + 1) p :=
  fun k hk => hp k (by omega)

theorem eta (hp : Weight (i + 1) n p) : Weight i (n + 1) (X * p) := by
  rintro (_ | k) hk
  · exact coeff_X_mul_zero _
  · rw [coeff_X_mul, hp k (by omega)]

theorem differentiate {p : A[X]} (hp : Weight i n p) : Weight i n (partialX p) := by
  intro k hk
  rw [coeff_partialX, hp k hk, map_zero]

end Weight

def Homogeneous (n : ℕ) (u : CE) : Prop :=
  Weight 0 n u.scalar ∧ Weight 1 n u.first ∧ Weight 1 n u.second ∧ Weight 2 n u.top

theorem Homogeneous.mul {u v : CE} (hu : Homogeneous n u) (hv : Homogeneous m v) :
    Homogeneous (n + m) (u * v) := by
  obtain ⟨ha, hb, hc, hd⟩ := hu
  obtain ⟨he, hf, hg, hh⟩ := hv
  exact ⟨ha.mul he, (ha.mul hf).add (hb.mul he), (ha.mul hg).add (hc.mul he),
    (((ha.mul hh).add (hd.mul he)).add (hb.mul hg)).sub (hc.mul hf)⟩

theorem Homogeneous.differential {u : CE} (hu : Homogeneous n u) :
    Homogeneous (n + 1) (Q u) := by
  obtain ⟨hp, ha, hb, hc⟩ := hu
  have ht : Weight 1 n (minor u.first u.second) := (hb.scalar _).sub (ha.scalar _)
  have hd : Weight 1 (n + 1) (partialX u.scalar - X * u.top) :=
    hp.differentiate.raise.sub hc.eta
  exact ⟨ht.eta, hd.scalar _, hd.scalar _, ht.differentiate.raise⟩

/-- Homogeneous classes are images of homogeneous cycles. -/
def ClassDegree (n : ℕ) (a : Cohomology) : Prop :=
  ∃ z : cycles, Homogeneous n z.1 ∧ Ideal.Quotient.mk boundaries z = a

/-- The ring equivalence and its inverse preserve each homogeneous piece
for |u| = 2. The inverse uses representatives constant in x. -/
theorem scalarCohomology_graded (n : ℕ) (a : Cohomology) :
    ClassDegree n a ↔ ∃ p : Line[X], Weight 0 n p ∧
      Ideal.Quotient.mk relation p = scalarCohomology a := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨restrictY z.1.scalar, ?_, ?_⟩
    · intro k hk
      rw [coeff_restrictY, hz.1 k hk, map_zero]
    · rw [scalarCohomology_mk, project_apply]
  · rintro ⟨p, hp, he⟩
    refine ⟨representative p, ⟨?_, Weight.zero, Weight.zero, Weight.zero⟩, ?_⟩
    · intro k hk
      change (extendY p).coeff k = 0
      rw [coeff_extendY, hp k hk, map_zero]
    · apply scalarCohomology.injective
      rw [scalarCohomology_mk, project_representative, he]

theorem odd_cohomology (n : ℕ) (a : Cohomology) (h : ClassDegree (2 * n + 1) a) :
    a = 0 := by
  obtain ⟨p, hp, he⟩ := (scalarCohomology_graded _ _).mp h
  have h0 : p = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun k =>
    (hp k (by omega)).trans (coeff_zero k).symm)
  apply scalarCohomology.injective
  rw [← he, h0, map_zero, map_zero]

end GlobalResolutions.Affine
