module

public import Submersion.Factorization.Compression.Internal

/-!
# Frobenius comparison and exact factorization on the puncture
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Submersion.Interval Interval.Local.Rational GramJets

variable {p k : ℕ} {I : Set ℝ} {G : ℝ → Op p} {C : ℝ → Mat p k} {D : ℝ → Mat p 2}
  {x : ℝ}

structure Smaller (C : ℝ → Mat p k) (D : ℝ → Mat p 2) (x : ℝ) : Prop where
  value : frobenius (D x) = frobenius (C x)
  first : frobenius (deriv D x) = frobenius (deriv C x)
  second : frobenius (deriv (deriv D) x) ≤ frobenius (deriv (deriv C) x)

theorem Smaller.jet (h : Smaller C D x) (j : ℕ) (hj : j ≤ 2) :
    frobenius (iteratedDeriv j D x) ≤ frobenius (iteratedDeriv j C x) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simpa using h.value.le
  · simpa using h.first.le
  simpa [iteratedDeriv_succ] using h.second

theorem sum_comparison (c : ContDiffAt ℝ 2 C x) (d : ContDiffAt ℝ 2 D x)
    (h : ∀ i, Compares (row i ∘ C) (row i ∘ D) x) : Smaller C D x := by
  have e (i) := (h i).first
  have b (i) := (h i).second
  have first {l : ℕ} {M : ℝ → Mat p l} (s : ContDiffAt ℝ 2 M x) (i : Fin p) :
      deriv (row i ∘ M) x = row i (deriv M x) := by simpa using row_jet s i 1 (by decide)
  have second {l : ℕ} {M : ℝ → Mat p l} (s : ContDiffAt ℝ 2 M x) (i : Fin p) :
      deriv (deriv (row i ∘ M)) x = row i (deriv (deriv M) x) := by
    simpa [iteratedDeriv_succ] using row_jet s i 2 le_rfl
  constructor <;> rw [row_sum, row_sum]
  · exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (h i).value)
  · apply congrArg Real.sqrt
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← first c i, ← first d i, e i]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← second c i, ← second d i]
  exact pow_le_pow_left₀ (norm_nonneg _) (b i) 2

structure Replacement (I : Set ℝ) (G : ℝ → Op p) (C : ℝ → Mat p k)
    (D : ℝ → Mat p 2) : Prop where
  zero : D 0 = 0
  regular : ContDiffOn ℝ 2 D (I \ {0})
  factor : ∀ x ∈ I, GramJets.gram (D x) = entries (G x)
  compare : ∀ x ∈ I \ {0}, Smaller C D x

theorem replacement (g : PositiveCurve I G) (s : ContDiffOn ℝ 2 C (I \ {0}))
    (eq : ∀ t ∈ I \ {0}, GramJets.gram (C t) = entries (G t)) :
    ∃ D : ℝ → Mat p 2, Replacement I G C D := by
  obtain ⟨w,r,z⟩ := Positive.punctured_root g
  obtain ⟨q,c,b⟩ := internal r s eq
  obtain ⟨u,e,compare⟩ := reduce c
  have sw : ContDiffOn ℝ 2 w (I \ {0}) := r.smooth.of_le (by simp)
  have sd := matrix_regular sw e.regular
  refine ⟨matrix w u, ?_, sd, ?_, ?_⟩
  · funext i j
    simp [matrix, z]
  · intro x hx
    by_cases h : x = 0
    · subst x
      funext i j
      simp [GramJets.gram, matrix, z, entries, g.rapid.zero]
    exact matrix_gram r e ⟨hx,h⟩
  intro x hx
  have mem := r.op.mem_nhds hx
  refine sum_comparison (s.contDiffAt mem) (sd.contDiffAt mem) (fun i ↦ ?_)
  rw [row_matrix]
  exact (compare (scalar w i) (contDiffOn_euclidean.mp sw i) x hx).congr
    ((r.op.eventually_mem hx).mono fun _ ht ↦ b i ht) EventuallyEq.rfl

end Submersion.Factorization.Compression
