module

public import Submersion.Factorization.Obstruction.Extension
public import Submersion.Factorization.Obstruction.Pair
public import Submersion.Factorization.Positive.Phase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The two-dimensional obstruction to first-order factorization

Both speeds are realized by integrating on the puncture. The matrix
has a C¹ zero extension, yet admits no C¹ pair on any right
neighborhood. The loss of C² regularity holds for every realization
of the same first gauge.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Compatibility Lift

def circle (φ : ℝ → ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun x ↦ Real.cos (φ x), fun x ↦ Real.sin (φ x)]

theorem rotate {a : ℕ → ℝ} (c : Centers a) (δ : ℝ) :
    ∃ n : Fin 2 → ℝ → ℝ, Motion δ n ∧ ∀ t ∈ Ioo 0 δ, speed n t = gauge a t := by
  have s : ContDiffOn ℝ ∞ (gauge a) (univ \ {0}) :=
    fun _ hx ↦ (c.smooth hx.2).contDiffWithinAt
  obtain ⟨φ, d⟩ := Positive.primitive ordConnected_univ isOpen_univ (mem_univ 0) s
  have sub : Ioo 0 δ ⊆ univ \ {0} := fun t ht ↦ ⟨mem_univ t, ht.1.ne'⟩
  have u : Motion δ (circle φ) := by
    constructor
    · intro i
      fin_cases i
      · exact (d.smooth.mono sub).cos
      · exact (d.smooth.mono sub).sin
    · intro x _
      rw [Fin.sum_univ_two]
      exact Real.cos_sq_add_sin_sq (φ x)
  refine ⟨circle φ, u, fun x hx ↦ ?_⟩
  have vel := d.rate x (sub hx)
  have l : deriv (circle φ 0) x = -Real.sin (φ x) * gauge a x := vel.cos.deriv
  have r : deriv (circle φ 1) x = Real.cos (φ x) * gauge a x := vel.sin.deriv
  apply (pow_left_inj₀ (speed_nonneg _ _) (zero_le_one.trans (c.lower x))
    (by decide : 2 ≠ 0)).mp
  rw [u.speed_sq hx, Fin.sum_univ_two, l, r, mul_pow, mul_pow, neg_sq,
    ← add_mul, Real.sin_sq_add_cos_sq, one_mul]

theorem realize (δ : ℝ) (pd : 0 < δ) :
    ∃ F : Fin 2 → Fin 2 → ℝ → ℝ, ∃ n m, Realization δ F n m := by
  obtain ⟨n, sn, ln⟩ := rotate first_centers δ
  obtain ⟨m, sm, rm⟩ := rotate second_centers δ
  let F (i j : Fin 2) (x : ℝ) := if 0 < x then height x * n i x * m j x else 0
  exact ⟨F, n, m, pd,
    ⟨sn, sm, height_smooth.contDiffOn, fun _ hx ↦ height_pos hx.1,
      fun _ hx _ _ ↦ ite_eq_left hx.1⟩,
    ln, rm, fun _ _ _ hx ↦ ite_eq_right (not_lt.mpr hx)⟩

theorem first_order_obstruction :
    ∃ F : Fin 2 → Fin 2 → ℝ → ℝ,
      (∀ i j, ContDiffOn ℝ 1 (F i j) (Ioo (-1) 1)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (F i j) (Ioo 0 1)) ∧
      (∀ i j x, x ≤ 0 → F i j x = 0) ∧
      (∀ x ∈ Ioo 0 1, (∃ i j, F i j x ≠ 0) ∧
        ∃ a b : Fin 2 → ℝ, ∀ i j, F i j x = a i * b j) ∧
      Rapid (mag F) ∧ Rapid (mag (vel F)) ∧
      (¬ ∀ i j, ContDiffAt ℝ 2 (F i j) 0) ∧
      ¬ ∃ A B : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffAt ℝ 1 A 0 ∧ ContDiffAt ℝ 1 B 0 ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, F i j t = A t i * B t j := by
  obtain ⟨F,n,m,d⟩ := realize 1 zero_lt_one
  refine ⟨F, d.extension, fun i j _ hx ↦ (d.form.entry hx i j).contDiffWithinAt,
    d.zero, fun x hx ↦ ⟨d.nonzero hx, fun i ↦ height x * n i x, fun j ↦ m j x,
      d.form.split x hx⟩, d.mass, d.velocity, no_second_order d.form d.pos ?_, ?_⟩
  · intro x hx
    rw [Compatibility.gauge, d.left x hx, max_eq_right (gauges x).1]
  rintro ⟨A,B,sa,sb,e⟩
  exact no_vector_pair d.form d.pos d.left d.right A B sa sb e

end Submersion.Factorization.Obstruction
