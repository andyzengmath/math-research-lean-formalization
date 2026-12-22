module

public import Submersion.Factorization.ScalarAux.Density
public import Submersion.Factorization.Scalar

/-!
# The finite-order density interface in two real components
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

def coordinate : Fin 2 → ℂ →L[ℝ] ℝ := ![Complex.reCLM, Complex.imCLM]

theorem coordinate_bound (i : Fin 2) (z : ℂ) : ‖coordinate i z‖ ≤ ‖z‖ := by
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem coordinate_square (z : ℂ) : ‖z‖^2 = ∑ i, coordinate i z ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
  simp [coordinate, sq]

def combine (v : Fin 2 → ℝ → ℝ) (x : ℝ) :=
  Complex.ofReal (v 0 x) + Complex.ofReal (v 1 x) * Complex.I

theorem split (v : Fin 2 → ℝ → ℝ) (i : Fin 2) : coordinate i ∘ combine v = v i := by
  funext t
  fin_cases i <;> simp [coordinate, combine]

theorem coordinate_jet {j : ℕ} {x : ℝ} {v : ℝ → ℂ} (i : Fin 2)
    (s : ContDiffAt ℝ j v x) :
    iteratedDeriv j (coordinate i ∘ v) x = coordinate i (iteratedDeriv j v x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, (coordinate i).iteratedFDeriv_comp_left s le_rfl,
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

theorem exact_density {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f) : ExactDensity f := by
  intro K k off m v reg eq ε pe
  have sv : ContDiff ℝ m (combine v) :=
    (Complex.ofRealCLM.contDiff.comp (reg 0)).add
      ((Complex.ofRealCLM.contDiff.comp (reg 1)).mul contDiff_const)
  have size (x) (_ : x ∈ (univ : Set ℝ)) : ‖combine v x‖^2 = f x := by
    rw [coordinate_square, eq]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (congrFun (split v i) x)
  obtain ⟨W, w, δ, op, inc, _, sw, ew, pos, small, err⟩ :=
    finite_zero_density k isOpen_univ (subset_univ _) s.contDiffOn sv.contDiffOn size off pe
  refine ⟨fun i ↦ coordinate i ∘ w, ?_, ?_, ?_⟩
  · intro i x hx
    exact (coordinate i).contDiff.contDiffAt.comp x (sw.contDiffAt (op.mem_nhds (inc hx)))
  · intro x hx
    rw [← ew x (inc hx), coordinate_square]
    rfl
  intro i x hx j hj
  have a : ContDiffAt ℝ j w x := (sw.contDiffAt (op.mem_nhds (inc hx))).of_le (by simp)
  have b : ContDiffAt ℝ j (combine v) x := sv.contDiffAt.of_le (by exact_mod_cast hj)
  rw [← split v i, coordinate_jet i a, coordinate_jet i b, ← map_sub]
  exact (coordinate_bound i _).trans ((err x hx j hj).trans (by
    nlinarith only [small, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pos.le]))

end Submersion.Factorization.ScalarAux
