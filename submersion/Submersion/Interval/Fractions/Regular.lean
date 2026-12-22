module

public import Submersion.Interval.Local.Bounds
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Rational functions regular on a closed interval

A single denominator works over the entire interval. Agreement on neighborhoods
ensures that ambient derivatives, including the two endpoint jets, are fixed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Polynomial

abbrev window (a : ℝ) := Icc (-a) a

def Regular (a : ℝ) (D : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], P.natDegree ≤ D ∧ Q.natDegree ≤ D ∧
    ∀ x ∈ window a, Q.eval x ≠ 0 ∧ f =ᶠ[𝓝 x] fun t ↦ P.eval t / Q.eval t

def Entries {b q : ℕ} (a : ℝ) (D : ℕ) (M : ℝ → Mat b q) : Prop :=
  ∀ i j, Regular a D (fun t ↦ M t i j)

variable {a : ℝ} {D E b q : ℕ} {f g : ℝ → ℝ} {M : ℝ → Mat b q}

theorem smooth_eval (P : ℝ[X]) : ContDiff ℝ ∞ (fun x ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial n c => simpa using
      (contDiff_const (c := c) (𝕜 := ℝ) (n := ∞)).mul (contDiff_id.pow n)

theorem Regular.smooth (h : Regular a D f) (x : ℝ) (hx : x ∈ window a) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨P, Q, _, _, h⟩ := h
  exact ((smooth_eval P).contDiffAt.div (smooth_eval Q).contDiffAt
    (h x hx).1).congr_of_eventuallyEq (h x hx).2

theorem Entries.smooth (h : Entries a D M) (x : ℝ) (hx : x ∈ window a) :
    ContDiffAt ℝ ∞ M x :=
  contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ (h i j).smooth x hx

theorem Regular.weaken (h : Regular a D f) (le : D ≤ E) : Regular a E f := by
  obtain ⟨P, Q, p, q, h⟩ := h
  exact ⟨P, Q, p.trans le, q.trans le, h⟩

theorem Entries.weaken (h : Entries a D M) (le : D ≤ E) : Entries a E M :=
  fun i j ↦ (h i j).weaken le

theorem Regular.poly {P : ℝ[X]} (h : P.natDegree ≤ D) :
    Regular a D (fun t ↦ P.eval t) := by
  exact ⟨P, 1, h, by simp, fun _ _ ↦ by simp⟩

theorem Regular.const (c : ℝ) : Regular a D (fun _ ↦ c) := by
  simpa using Regular.poly (P := C c) (a := a) (D := D) (by simp)

theorem Regular.scale (h : Regular a D f) (c : ℝ) :
    Regular a D (fun t ↦ c * f t) := by
  obtain ⟨P, Q, p, q, h⟩ := h
  refine ⟨C c * P, Q, (natDegree_C_mul_le ..).trans p, q, fun x hx ↦ ⟨(h x hx).1, ?_⟩⟩
  filter_upwards [(h x hx).2] with t ht
  simp only [ht, eval_mul, eval_C, mul_div_assoc]

theorem Entries.scale (h : Entries a D M) (c : ℝ) :
    Entries a D (fun t ↦ c • M t) :=
  fun i j ↦ (h i j).scale c

theorem Regular.mul (hf : Regular a D f) (hg : Regular a E g) :
    Regular a (D + E) (fun t ↦ f t * g t) := by
  obtain ⟨P, Q, p, q, h⟩ := hf
  obtain ⟨R, S, r, s, k⟩ := hg
  refine ⟨P*R, Q*S, natDegree_mul_le.trans (add_le_add p r),
    natDegree_mul_le.trans (add_le_add q s), fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [eval_mul]
    exact mul_ne_zero (h x hx).1 (k x hx).1
  filter_upwards [(h x hx).2, (k x hx).2] with t ht kt
  simp only [ht, kt, eval_mul, div_mul_div_comm]

theorem Regular.add (hf : Regular a D f) (hg : Regular a E g) :
    Regular a (D + E) (fun t ↦ f t + g t) := by
  obtain ⟨P, Q, p, q, h⟩ := hf
  obtain ⟨R, S, r, s, k⟩ := hg
  refine ⟨P*S + Q*R, Q*S, (natDegree_add_le ..).trans
    (max_le (natDegree_mul_le.trans (add_le_add p s))
      (natDegree_mul_le.trans (add_le_add q r))),
    natDegree_mul_le.trans (add_le_add q s), fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [eval_mul]
    exact mul_ne_zero (h x hx).1 (k x hx).1
  filter_upwards [(h x hx).2, (k x hx).2,
    (smooth_eval Q).continuous.continuousAt.eventually_ne (h x hx).1,
    (smooth_eval S).continuous.continuousAt.eventually_ne (k x hx).1] with t ht kt qt st
  simp only [ht, kt, eval_add, eval_mul]
  field_simp

variable {ι : Type} {u : ι → ℝ → ℝ}

theorem Regular.sum (s : Finset ι) (h : ∀ i, Regular a D (u i)) :
    Regular a (s.card * D) (fun t ↦ ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (a := a) (D := 0) 0)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.succ_mul, add_comm D] using (h i).add ih

theorem Regular.prod (s : Finset ι) (h : ∀ i, Regular a D (u i)) :
    Regular a (s.card * D) (fun t ↦ ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (a := a) (D := 0) 1)
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.succ_mul, add_comm D] using (h i).mul ih

end Submersion.Interval.Fractions
