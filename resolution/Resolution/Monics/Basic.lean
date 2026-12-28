module

public import Resolution.Analysis.Matrices
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Monic functions in separate directions

A smooth function on a normed space is monic along a vector `u` if its restriction to every line
parallel to `u` is a monic polynomial of a fixed degree. Two such functions, each constant along
the direction of the other, are the data of the theorem on separated monics.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On every line parallel to `u`, the function `P` is a monic polynomial of degree `d`. -/
def MonicAlong (u : X) (d : ℕ) (P : X → ℝ) : Prop :=
  ∀ x, ∃ q : Polynomial ℝ, q.Monic ∧ q.natDegree = d ∧ ∀ t : ℝ, P (x + t • u) = q.eval t

/-- `P` is constant on every line parallel to `v`. -/
def ConstantAlong (v : X) (P : X → ℝ) : Prop := ∀ (x : X) (t : ℝ), P (x + t • v) = P x

/-- Two smooth functions, monic along `u` and along `v` respectively, each constant in the
direction of the other. -/
structure SeparatedMonics (u v : X) (P Q : X → ℝ) : Prop where
  smooth_left : ContDiff ℝ ∞ P
  smooth_right : ContDiff ℝ ∞ Q
  monic_left : ∃ d, MonicAlong u d P
  monic_right : ∃ e, MonicAlong v e Q
  constant_left : ConstantAlong v P
  constant_right : ConstantAlong u Q

theorem MonicAlong.mul {u : X} {d e : ℕ} {P Q : X → ℝ} (hP : MonicAlong u d P)
    (hQ : MonicAlong u e Q) : MonicAlong u (d + e) fun x ↦ P x * Q x := by
  intro x
  obtain ⟨p, mp, dp, ep⟩ := hP x
  obtain ⟨q, mq, dq, eq⟩ := hQ x
  exact ⟨p * q, mp.mul mq, by rw [mp.natDegree_mul mq, dp, dq], fun t ↦ by
    simp only [ep, eq, Polynomial.eval_mul]⟩

/-- The nonzero set of a monic function is dense. -/
theorem MonicAlong.dense {u : X} {d : ℕ} {P : X → ℝ} (h : MonicAlong u d P) :
    Dense {x | P x ≠ 0} := by
  intro x
  obtain ⟨q, mq, -, eq⟩ := h x
  have cont : Continuous fun t : ℝ ↦ x + t • u := by fun_prop
  have dense : Dense {t : ℝ | q.IsRoot t}ᶜ :=
    (Polynomial.finite_setOfPred_isRoot mq.ne_zero).countable.dense_compl ℝ
  have mem := map_mem_closure (t := {x | P x ≠ 0}) cont (dense 0) fun t ht ↦ by
    change P (x + t • u) ≠ 0
    rw [eq]
    exact ht
  simpa using mem

theorem MonicAlong.frequently {u : X} {d : ℕ} {P : X → ℝ} (h : MonicAlong u d P) (x : X) :
    ∃ᶠ x' in 𝓝 x, P x' ≠ 0 :=
  mem_closure_iff_frequently.mp (h.dense x)

namespace SeparatedMonics

variable {u v : X} {P Q : X → ℝ}

theorem symm (h : SeparatedMonics u v P Q) : SeparatedMonics v u Q P :=
  ⟨h.smooth_right, h.smooth_left, h.monic_right, h.monic_left, h.constant_right, h.constant_left⟩

theorem sq_left (h : SeparatedMonics u v P Q) : SeparatedMonics u v (fun x ↦ P x * P x) Q := by
  obtain ⟨d, hd⟩ := h.monic_left
  exact ⟨h.smooth_left.mul h.smooth_left, h.smooth_right, ⟨_, hd.mul hd⟩, h.monic_right,
    fun x t ↦ by simp only [h.constant_left x t], h.constant_right⟩

theorem sq_right (h : SeparatedMonics u v P Q) : SeparatedMonics u v P fun x ↦ Q x * Q x :=
  h.symm.sq_left.symm

/-- Pull back along the first projection. -/
theorem comp_fst {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : SeparatedMonics u v P Q) :
    SeparatedMonics (X := X × Y) (u, 0) (v, 0) (fun x ↦ P x.1) fun x ↦ Q x.1 := by
  obtain ⟨d, hd⟩ := h.monic_left
  obtain ⟨e, he⟩ := h.monic_right
  exact ⟨h.smooth_left.comp contDiff_fst, h.smooth_right.comp contDiff_fst,
    ⟨d, fun x ↦ hd x.1⟩, ⟨e, fun x ↦ he x.1⟩, fun x t ↦ h.constant_left x.1 t,
    fun x t ↦ h.constant_right x.1 t⟩

end SeparatedMonics

end Resolution
