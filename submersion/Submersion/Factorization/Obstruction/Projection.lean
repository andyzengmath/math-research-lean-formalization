module

public import Submersion.Factorization.Obstruction.Loss

/-!
# Signed amplitudes of proposed factors

Projecting onto the moving unit vectors gives differentiable scalar
amplitudes on the puncture. This works with either choice of signs.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Compatibility Lift

variable {p q : ℕ} {F : Fin p → Fin q → ℝ → ℝ} {δ x : ℝ}
  {n a : Fin p → ℝ → ℝ} {m b : Fin q → ℝ → ℝ}

def amplitude (n a : Fin p → ℝ → ℝ) (x : ℝ) := ∑ i, n i x * a i x

theorem contract (u : Motion δ m) (h : x ∈ Ioo 0 δ) {A D : ℝ}
    (e : ∀ j, A * b j x = D * m j x) : A * amplitude m b x = D := by
  calc
    _ = ∑ j, D * m j x ^ 2 := by
      rw [amplitude, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_left_comm, e]
        ring
    _ = D := by rw [← Finset.mul_sum, u.unit _ h, mul_one]

theorem projected (d : Form F δ height n m) (h : x ∈ Ioo 0 δ)
    (e : ∀ i j, F i j x = a i x * b j x) :
    amplitude n a x * amplitude m b x = height x ∧
      (∀ i, a i x = amplitude n a x * n i x) ∧
      (∀ j, b j x = amplitude m b x * m j x) := by
  have l (i) : a i x * amplitude m b x = height x * n i x :=
    contract d.right h (fun j ↦ (e i j).symm.trans (d.split x h i j))
  have r (j) : b j x * amplitude n a x = height x * m j x :=
    contract d.left h fun i ↦ by rw [mul_comm (b j x), ← e, d.split x h, mul_right_comm]
  have eq : amplitude n a x * amplitude m b x = height x := by
    rw [mul_comm]
    exact contract d.left h fun i ↦ (mul_comm _ _).trans (l i)
  have nz : amplitude n a x * amplitude m b x ≠ 0 := eq.trans_ne (d.pos x h).ne'
  refine ⟨eq, fun i ↦ ?_, fun j ↦ ?_⟩
  · apply mul_right_cancel₀ (right_ne_zero_of_mul nz)
    rw [l, mul_right_comm (amplitude n a x), eq]
  apply mul_right_cancel₀ (left_ne_zero_of_mul nz)
  rw [r, mul_right_comm (amplitude m b x), mul_comm (amplitude m b x), eq]

def variation (a : Fin p → ℝ → ℝ) (x : ℝ) := ∑ i, |deriv (a i) x|

theorem variation_near (s : ∀ i, ContDiffAt ℝ 1 (a i) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:ℝ),
      (∀ i, DifferentiableAt ℝ (a i) x) ∧ variation a x ≤ C := by
  have c (i) : ContinuousAt (fun t ↦ |deriv (a i) t|) 0 := by
    simpa using norm_jet_continuous (i := 1) (f := a i) (by simpa using s i)
  have ct : ContinuousAt (variation a) 0 :=
    tendsto_finsetSum _ fun i _ ↦ c i
  have reg : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i, DifferentiableAt ℝ (a i) x :=
    eventually_all.mpr fun i ↦ ((s i).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt one_ne_zero
  have nn : 0 ≤ variation a 0 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨variation a 0 + 1, by positivity, ?_⟩
  filter_upwards [reg, ct.eventually (gt_mem_nhds (lt_add_one _))] with x h j
  exact ⟨h, j.le⟩

theorem test_deriv_bound {u : Fin p → ℝ} (s : ∀ i, DifferentiableAt ℝ (a i) x)
    (b : ∑ i, u i ^ 2 ≤ 1) : |deriv (component a u) x| ≤ variation a x := by
  have eq : deriv (component a u) x = ∑ i, u i * deriv (a i) x :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (s i).hasDerivAt.const_mul (u i)).deriv
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have le : |u i| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (Finset.single_le_sum (f := fun j ↦ u j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans b
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) le

end Submersion.Factorization.Obstruction
