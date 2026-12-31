module

public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

/-!
# Comparisons of nearby idempotents

The comparison from P to Q maps the image of P to the image of Q and
its complementary summand to the complementary summand of Q. It is the
identity when P and Q agree.
-/

open Filter
open scoped Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

section Algebra

variable {R : Type*} [Ring R] {P Q : R}

/-- The elementary comparison for a pair of idempotents. -/
def step (P Q : R) : R := Q * P + (1 - Q) * (1 - P)

theorem step_self (h : P * P = P) : step P P = 1 := by
  have e : (1 - P) * P = 0 := by rw [sub_mul, one_mul, h, sub_self]
  rw [step, h, mul_sub, mul_one, e, sub_zero, add_sub_cancel]

theorem step_mul (hp : P * P = P) (hq : Q * Q = Q) :
    step P Q * P = Q * step P Q := by
  have ep : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have eq : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  rw [step, add_mul, mul_assoc, hp, mul_assoc, ep, mul_zero, add_zero, mul_add,
    ← mul_assoc, hq, ← mul_assoc, eq, zero_mul, add_zero]

/-- Compare P to the first sample, then apply the successive comparisons
in path order, multiplying each new factor on the left. -/
def composite (P : R) (q : ℕ → R) : ℕ → R :=
  Nat.rec (step P (q 0)) fun i a => step (q i) (q (i + 1)) * a

theorem composite_succ (P : R) (q : ℕ → R) (n : ℕ) :
    composite P q (n + 1) = step (q n) (q (n + 1)) * composite P q n := rfl

theorem composite_mul {q : ℕ → R} {n : ℕ} (hp : P * P = P)
    (hq : ∀ i ≤ n, q i * q i = q i) :
    composite P q n * P = q n * composite P q n := by
  induction n with
  | zero => exact step_mul hp (hq 0 le_rfl)
  | succ n ih =>
    rw [composite_succ, mul_assoc, ih (fun i h => hq i (Nat.le_succ_of_le h)),
      ← mul_assoc, step_mul (hq n (Nat.le_succ _)) (hq (n + 1) le_rfl), mul_assoc]

theorem composite_isUnit {q : ℕ → R} {n : ℕ} (h : IsUnit (step P (q 0)))
    (hs : ∀ i < n, IsUnit (step (q i) (q (i + 1)))) :
    IsUnit (composite P q n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [composite_succ]
    exact (hs n (Nat.lt_succ_self n)).mul (ih fun i hi => hs i (Nat.lt_succ_of_lt hi))

end Algebra

variable {R Z : Type*} [NormedRing R] [CompleteSpace R] [TopologicalSpace Z]
    {P Q : Z → R} {z : Z}

/-- Openness of the units makes the comparison invertible near equality. -/
theorem eventually_step_isUnit (hp : ContinuousAt P z) (hq : ContinuousAt Q z)
    (he : P z = Q z) (hi : P z * P z = P z) :
    ∀ᶠ w in 𝓝 z, IsUnit (step (P w) (Q w)) := by
  have hc : ContinuousAt (fun w => step (P w) (Q w)) z :=
    (hq.mul hp).add ((continuousAt_const.sub hq).mul (continuousAt_const.sub hp))
  have hu : IsUnit (step (P z) (Q z)) := by
    rw [← he, step_self hi]
    exact isUnit_one
  exact hc.preimage_mem_nhds (Units.isOpen.mem_nhds hu)

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
