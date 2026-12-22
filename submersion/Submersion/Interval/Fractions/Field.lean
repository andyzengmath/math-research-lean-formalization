module

public import Submersion.Interval.Fractions.Reduction
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Identifying regular real representatives with rational functions

An identity on a real interval of positive length is an identity in the
fraction field. We track a single bounded-degree representation for each
entry and use arbitrary cleared denominators for sums and products.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Polynomial

abbrev FunctionField := FractionRing ℝ[X]
abbrev embed := algebraMap ℝ[X] FunctionField
abbrev RMat (b q : ℕ) := Matrix (Fin b) (Fin q) FunctionField

def Represents (a : ℝ) (f : ℝ → ℝ) (y : FunctionField) : Prop :=
  ∃ P Q : ℝ[X], embed P = embed Q * y ∧
    ∀ t ∈ window a, Q.eval t ≠ 0 ∧ P.eval t = Q.eval t * f t

def Presentation {b q : ℕ} (a : ℝ) (D : ℕ) (M : ℝ → Mat b q) (A : RMat b q) : Prop :=
  ∀ i j, ∃ P Q : ℝ[X], P.natDegree ≤ D ∧ Q.natDegree ≤ D ∧ embed P / embed Q = A i j ∧
    ∀ x ∈ window a, Q.eval x ≠ 0 ∧ (fun t ↦ M t i j) =ᶠ[𝓝 x] fun t ↦ P.eval t / Q.eval t

variable {a : ℝ} {D b q : ℕ} {f g : ℝ → ℝ} {u v : FunctionField}
  {A : RMat b q} {M : ℝ → Mat b q}

theorem denominator_ne (ha : 0 < a) {Q : ℝ[X]} (q : ∀ t ∈ window a, Q.eval t ≠ 0) :
    embed Q ≠ 0 := by
  intro h
  have e : Q = 0 := IsFractionRing.injective ℝ[X] FunctionField (h.trans (map_zero embed).symm)
  exact q 0 ⟨by linarith, ha.le⟩ (by rw [e, eval_zero])

theorem Entries.present (h : Entries a D M) : ∃ A, Presentation a D M A := by
  unfold Entries Regular at h
  choose P Q d e r using h
  exact ⟨Matrix.of (fun i j ↦ embed (P i j) / embed (Q i j)),
    fun i j ↦ ⟨_, _, d i j, e i j, rfl, r i j⟩⟩

theorem Presentation.entries (h : Presentation a D M A) : Entries a D M := by
  intro i j
  obtain ⟨P, Q, d, e, _, r⟩ := h i j
  exact ⟨P, Q, d, e, r⟩

theorem Presentation.entry (h : Presentation a D M A) (ha : 0 < a) (i j) :
    Represents a (fun t ↦ M t i j) (A i j) := by
  obtain ⟨P, Q, _, _, r, eq⟩ := h i j
  have ne := denominator_ne ha (Q := Q) (fun t ht ↦ (eq t ht).1)
  refine ⟨P, Q, by rw [← r, mul_div_cancel₀ _ ne], fun t ht ↦ ⟨(eq t ht).1, ?_⟩⟩
  have l : M t i j = P.eval t / Q.eval t := (eq t ht).2.eq_of_nhds
  dsimp only
  rw [l, mul_div_cancel₀ _ (eq t ht).1]

theorem Represents.int (n : ℤ) : Represents a (fun _ ↦ n) n :=
  ⟨n, 1, by simp, fun _ _ ↦ by simp⟩

theorem Represents.add (h : Represents a f u) (k : Represents a g v) :
    Represents a (fun t ↦ f t + g t) (u+v) := by
  obtain ⟨P, Q, p, e⟩ := h
  obtain ⟨R, S, r, d⟩ := k
  refine ⟨P*S+Q*R, Q*S, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [map_add, map_mul, map_mul, map_mul, p, r]
    ring
  · rw [eval_mul]
    exact mul_ne_zero (e t ht).1 (d t ht).1
  simp only [eval_add, eval_mul, (e t ht).2, (d t ht).2]
  ring

theorem Represents.mul (h : Represents a f u) (k : Represents a g v) :
    Represents a (fun t ↦ f t * g t) (u*v) := by
  obtain ⟨P, Q, p, e⟩ := h
  obtain ⟨R, S, r, d⟩ := k
  refine ⟨P*R, Q*S, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [map_mul, map_mul, p, r, mul_mul_mul_comm]
  · rw [eval_mul]
    exact mul_ne_zero (e t ht).1 (d t ht).1
  rw [eval_mul, eval_mul, (e t ht).2, (d t ht).2, mul_mul_mul_comm]

theorem Represents.zero_iff (ha : 0 < a) (h : Represents a f u) :
    u = 0 ↔ ∀ t ∈ window a, f t = 0 := by
  obtain ⟨P, Q, p, e⟩ := h
  constructor
  · intro hu t ht
    have z : P = 0 := IsFractionRing.injective ℝ[X] FunctionField (by
      change embed P = embed 0
      rw [p, hu, mul_zero, map_zero])
    exact (mul_eq_zero.mp ((e t ht).2.symm.trans (by rw [z, eval_zero]))).resolve_left (e t ht).1
  intro z
  have hp : P = 0 := by
    apply eq_of_infinite_eval_eq
    apply (Icc_infinite (show -a < a by linarith)).mono
    intro t ht
    change P.eval t = (0 : ℝ[X]).eval t
    rw [(e t ht).2, z t ht, mul_zero, eval_zero]
  rw [hp, map_zero] at p
  exact (mul_eq_zero.mp p.symm).resolve_left (denominator_ne ha (fun _ ht ↦ (e _ ht).1))

theorem Represents.unique (ha : 0 < a) (h : Represents a f u) (k : Represents a g v)
    (e : EqOn f g (window a)) : u = v := by
  have neg : Represents a (fun _ ↦ -1) (-1) := by simpa using Represents.int (a := a) (-1)
  have eq := (Represents.zero_iff ha (h.add (neg.mul k))).mpr
    (fun t ht ↦ by simp [e ht])
  exact sub_eq_zero.mp (by simpa [← sub_eq_add_neg] using eq)

variable {ι : Type} {F : ι → ℝ → ℝ} {U : ι → FunctionField}

theorem Represents.sum (s : Finset ι) (h : ∀ i, Represents a (F i) (U i)) :
    Represents a (fun t ↦ ∑ i ∈ s, F i t) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Represents.int (a := a) 0
  | @insert i s hi ih => simpa [hi] using (h i).add ih

theorem Represents.prod (s : Finset ι) (h : ∀ i, Represents a (F i) (U i)) :
    Represents a (fun t ↦ ∏ i ∈ s, F i t) (∏ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Represents.int (a := a) 1
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

end Submersion.Interval.Fractions
