module

public import Submersion.Factorization.Obstruction.Envelope

/-!
# The prescribed dyadic centers, widths and heights

Indices start at the paper's first positive dyadic index. The
elementary bound exp(-1/r²) ≤ r² suffices at every scale.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Real

def radius (k : ℕ) : ℝ := (1/2)^(k+1)
def level (k : ℕ) := base (radius k)
def peak (k : ℕ) := (level k ^ 2)⁻¹
def width (k : ℕ) := level k ^ 4
def other (k : ℕ) := radius k + 4 * width k

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

theorem radius_le (k : ℕ) : radius k ≤ 1/2 :=
  pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)

theorem radius_step {k l : ℕ} (h : k < l) : radius l ≤ radius k / 2 := by
  have le : (1/2 : ℝ)^(l+1) ≤ (1/2)^(k+1+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold radius
  rw [pow_succ _ (k+1), mul_one_div] at le
  exact le

theorem radius_zero : Tendsto radius atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem level_pos (k : ℕ) : 0 < level k := base_pos (radius_pos k)

theorem level_le (k : ℕ) : level k ≤ radius k ^ 2 := by
  have p := radius_pos k
  rw [level, base_exp p, Real.exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem level_small (k : ℕ) : level k < 1 :=
  (level_le k).trans_lt ((pow_le_pow_left₀ (radius_pos k).le (radius_le k) 2).trans_lt
    (by norm_num))

theorem level_zero : Tendsto level atTop (𝓝 0) := by
  have c := base_smooth.continuous.tendsto 0
  rw [show base 0 = 0 by simp [base]] at c
  exact c.comp radius_zero

theorem peak_exp (k : ℕ) : peak k = exp (2 / radius k ^ 2) := by
  rw [peak, level, base_exp (radius_pos k), ← exp_natCast_mul, ← exp_neg]
  congr 1
  norm_num
  ring

theorem peak_gt (k : ℕ) : 1 < peak k := by
  have := radius_pos k
  rw [peak_exp, one_lt_exp_iff]
  positivity

theorem width_exp (k : ℕ) : width k = exp (-4 / radius k ^ 2) := by
  rw [width, level, base_exp (radius_pos k), ← exp_natCast_mul]
  congr 1
  norm_num
  ring

theorem width_pos (k : ℕ) : 0 < width k := pow_pos (level_pos k) _

theorem width_le (k : ℕ) : width k ≤ radius k / 100 := by
  have p := radius_pos k
  have h := pow_le_pow_left₀ (level_pos k).le (level_le k) 4
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le (radius_le k) 7) p.le
  unfold width
  linarith only [p, h, b]

theorem radius_lt (k : ℕ) : radius k < other k := by
  unfold other
  linarith [width_pos k]

theorem other_zero : Tendsto other atTop (𝓝 0) := by
  have h := radius_zero.add ((level_zero.pow 4).const_mul 4)
  change Tendsto (fun x ↦ radius x + 4 * level x ^ 4) atTop (𝓝 0)
  simpa using h

theorem peak_mass (k : ℕ) : height (radius k) * peak k = level k := by
  change level k ^ 3 * (level k ^ 2)⁻¹ = level k
  have := (level_pos k).ne'
  field_simp

end Submersion.Factorization.Obstruction
