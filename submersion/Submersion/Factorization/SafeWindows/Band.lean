module

public import Submersion.Factorization.SafeWindows.System

/-!
# The signed quantity controlling the large radial regime

While the radial magnitude is at least four, Z times the sum of the
two amplitudes has nonpositive derivative in both crossing bands.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Factorization.SafeWindows

variable {p q z dp dq dz : ℝ}

theorem small_sum (np : 0 ≤ p) (nq : 0 ≤ q) (large : 4 ≤ |z|)
    (small : |z * (p+q)| ≤ 1/25) : p ≤ 1/100 ∧ q ≤ 1/100 := by
  rw [abs_mul, abs_of_nonneg (add_nonneg np nq)] at small
  have b := (mul_le_mul_of_nonneg_right large (add_nonneg np nq)).trans small
  constructor <;> linarith

theorem Rates.decrease (e : Rates p q z dp dq dz) (np : 0 ≤ p) (nq : 0 ≤ q)
    (large : 4 ≤ |z|) (low : 1/100 ≤ |z * (p+q)|) (high : |z * (p+q)| ≤ 1/25) :
    dz * (p+q) + z * (dp+dq) ≤ 0 := by
  obtain ⟨hp,hq⟩ := small_sum np nq large high
  have zp := abs_nonneg z
  have b : 4^2 ≤ z^2 := by simpa using pow_le_pow_left₀ (by norm_num) large 2
  have d : dz ≤ 0 := by
    linarith only [b, pow_le_pow_left₀ np hp 2, pow_le_pow_left₀ nq hq 2,
      (abs_le.mp e.radial).2]
  refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg d (add_nonneg np nq)) ?_
  let err := dp + 3/2*z*p + (dq + 3/2*z*q)
  have w : |err| ≤ 1/10000 + 1/10000 :=
    (abs_add_le _ _).trans (add_le_add e.left e.right)
  have bound := (le_abs_self (z * err)).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left w zp :
    |z * err| ≤ |z| * (1/10000+1/10000))
  rw [abs_mul, abs_of_nonneg (add_nonneg np nq)] at low
  have gain := mul_le_mul_of_nonneg_left low zp
  rw [← mul_assoc |z|, ← sq, sq_abs] at gain
  unfold err at bound
  linarith only [gain, bound, zp]

variable {J : Set ℝ} {P Q Z : ℝ → ℝ} {a b x : ℝ}

theorem Controlled.band (d : Controlled J P Q Z) (s : uIcc a b ⊆ J) :
    ∀ᵐ t, t ∈ uIcc a b → 4 ≤ |Z t| → |joint P Q Z t| ∈ Icc (1/100) (1/25) →
      deriv (joint P Q Z) t ≤ 0 := by
  have p := ac_of_local d.left s
  have q := ac_of_local d.right s
  have z := (d.radial.mono s).absolutelyContinuousOnInterval
  filter_upwards [d.rates, p.ae_differentiableAt, q.ae_differentiableAt,
    z.ae_differentiableAt] with t e dp dq dz ht large hi
  unfold joint
  rw [deriv_fun_mul (dz ht) ((dp ht).fun_add (dq ht)), deriv_fun_add (dp ht) (dq ht)]
  exact (e (s ht)).decrease (d.p _ (s ht)) (d.q _ (s ht)) large hi.1 hi.2

theorem Controlled.forward (d : Controlled J P Q Z) (ab : a ≤ b) (s : Icc a b ⊆ J)
    (z : ∀ t ∈ Icc a b, 4 ≤ Z t) (start : |joint P Q Z a| ≤ 1/100) :
    |joint P Q Z b| ≤ 1/25 := by
  have nn (x) (hx : x ∈ Icc a b) : 0 ≤ joint P Q Z x :=
    mul_nonneg (by linarith [z x hx]) (add_nonneg (d.p _ (s hx)) (d.q _ (s hx)))
  rw [abs_of_nonneg (nn _ (right_mem_Icc.mpr ab))]
  have seg : uIcc a b ⊆ J := by rwa [uIcc_of_le ab]
  by_contra! high
  apply blocked (d.joint_ac seg) ab (by norm_num : (1:ℝ)/100 < 1/25)
    ((le_abs_self _).trans start) high.le
  filter_upwards [d.band seg] with t ht h low
  rw [uIcc_of_le ab] at ht
  exact ht h ((z t h).trans (le_abs_self _)) (by rwa [abs_of_nonneg (nn t h)])

theorem Controlled.backward (d : Controlled J P Q Z) (ab : a ≤ b) (s : Icc a b ⊆ J)
    (z : ∀ t ∈ Icc a b, Z t ≤ -4) (start : |joint P Q Z b| ≤ 1/100) :
    |joint P Q Z a| ≤ 1/25 := by
  have nn (x) (hx : x ∈ Icc a b) : joint P Q Z x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [z x hx])
      (add_nonneg (d.p _ (s hx)) (d.q _ (s hx)))
  rw [abs_of_nonpos (nn _ (left_mem_Icc.mpr ab))]
  have seg : uIcc a b ⊆ J := by rwa [uIcc_of_le ab]
  by_contra! high
  apply blocked (d.joint_ac seg) ab (by norm_num : -(1:ℝ)/25 < -1/100)
    (by linarith) (by linarith [(abs_le.mp start).1])
  filter_upwards [d.band seg] with t ht h low
  rw [uIcc_of_le ab] at ht
  apply ht h (by linarith [z _ h, neg_le_abs (Z t)])
  rw [abs_of_nonpos (nn _ h)]
  exact ⟨by linarith [low.2], by linarith [low.1]⟩

end Submersion.Factorization.SafeWindows
