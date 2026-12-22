module

public import Submersion.Factorization.Bony.Roots
public import Submersion.Interval.Monic.Degree
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex lifts with a uniform bound for the monic factor

A real double root is the case of imaginary part zero. The estimate
uses the degree and never the separation between roots.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Local

variable {I : Set ℝ} {A B a z b : ℝ} {k m : ℕ} {h : ℝ → ℝ}

theorem product_bound {u v : ℝ → ℂ} (p : Bound I m u A) (q : Bound I m v B) :
    Bound I m (fun t ↦ u t * v t) (2^m*A*B) := by
  have pa := p.jets.1
  have pb := q.jets.1
  refine ⟨fun t ht ↦ (p.smooth t ht).mul (q.smooth t ht), by positivity, ?_⟩
  intro t ht j hj
  rw [iteratedDeriv_fun_mul ((p.smooth t ht).of_le (by simp))
    ((q.smooth t ht).of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*A*B := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have l := Finset.mem_range_succ_iff.mp hi
      gcongr
      · exact p.jets.2 _ ht _ (by omega)
      · exact q.jets.2 _ ht _ (by omega)
    _ = 2^j*A*B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast
    _ ≤ _ := by
      gcongr
      norm_num

def factor (z b t : ℝ) : ℂ := ↑(t-z) + (b:ℂ)*Complex.I

theorem factor_sq (z b t : ℝ) : ‖factor z b t‖^2 = (t-z)^2+b^2 := by
  rw [Complex.sq_norm, factor, Complex.normSq_add_mul_I]

theorem factor_bound (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a)
    (hb : b ∈ Ico (0:ℝ) a) (m : ℕ) : Bound (box a) m (factor z b) 3 := by
  have l := ((linear_bound ha hz m).restrict (box_mono (show a ≤ 2*a by linarith [ha.1])))
    |>.linear Complex.ofRealCLM (fun t ↦ le_of_eq (Complex.norm_real t))
  have r : ‖(b:ℂ)*Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1, Complex.norm_I, mul_one]
    linarith [ha.2, hb.2]
  exact (l.add (constant_bound m r)).weaken (by norm_num)

theorem polynomial_pair (ha : a ∈ Ioo (0:ℝ) (1/4)) (sp : Local.Split a k h)
    (nonneg : ∀ t ∈ box a, 0 ≤ h t) (m : ℕ) :
    ∃ u : ℝ → ℂ, Bound (box a) m u ((2^m*3)^k) ∧ ∀ t, ‖u t‖^2 = h t := by
  have ge : (1:ℝ) ≤ 2^m*3 := by
    linarith only [one_le_pow₀ (n := m) (by norm_num : (1:ℝ) ≤ 2)]
  induction k using Nat.strong_induction_on generalizing h with
  | ind k ih =>
    rcases eq_zero_or_pos k with rfl | pk
    · cases sp with
      | one => exact ⟨_, constant_bound m (c := (1:ℂ)) (by simp), by simp⟩
    obtain ⟨l, g, z, b, e, sg, hz, hb, eq, good⟩ := peel sp pk nonneg
    obtain ⟨v, hv, val⟩ := ih l (by omega) sg good
    refine ⟨_, (product_bound (factor_bound ha hz hb m) hv).weaken ?_, ?_⟩
    · rw [← pow_succ']
      exact pow_le_pow_right₀ ge (by omega)
    · intro t
      rw [norm_mul, mul_pow, factor_sq, val, eq]

end Submersion.Factorization.Bony
