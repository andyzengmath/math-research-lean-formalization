module

public import Submersion.Interval.Fractions.RealRoot

/-!
# Reciprocal estimates for an exterior real pole

The dilation identity at one gives the precise loss of one power of
the pole distance for each extra derivative.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a z c ρ B : ℝ} {m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f g : ℝ → V}

theorem transfer_bound (ha : 0 < a) (b : Bound (window a) m f B)
    (s : ∀ t ∈ window a, ContDiffAt ℝ ∞ g t) (e : EqOn f g (window a)) :
    Bound (window a) m g B := by
  have u := uniqueDiffOn_Icc (show -a < a by linarith)
  refine ⟨s, b.jets.1, ?_⟩
  intro t ht j hj
  have eq : iteratedDerivWithin j f (window a) t = iteratedDerivWithin j g (window a) t :=
    iteratedDerivWithin_congr e ht
  rw [iteratedDerivWithin_eq_iteratedDeriv u ((b.smooth t ht).of_le (by simp)) ht,
    iteratedDerivWithin_eq_iteratedDeriv u ((s t ht).of_le (by simp)) ht] at eq
  rw [← eq]
  exact b.jets.2 t ht j hj

structure Closest (a z c : ℝ) : Prop where
  mem : c ∈ window a
  gap : |z-c| ≤ 1
  lower : ∀ x ∈ window a, |z-c| ≤ |x-z|

theorem closest (ha : 0 < a) (hz : |z| ≤ a+1) : ∃ c, Closest a z c := by
  obtain ⟨l, r⟩ := abs_le.mp hz
  by_cases e : z < -a
  · refine ⟨-a, left_mem_Icc.mpr (by linarith), abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    intro x hx
    rw [abs_of_neg (by linarith : z - -a < 0)]
    linarith [hx.1, le_abs_self (x-z)]
  by_cases u : a < z
  · refine ⟨a, right_mem_Icc.mpr (by linarith), abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    intro x hx
    rw [abs_of_pos (by linarith : 0 < z-a)]
    linarith [hx.2, neg_le_abs (x-z)]
  exact ⟨z, ⟨le_of_not_gt e, le_of_not_gt u⟩, by simp, fun x _ ↦ by simp⟩

theorem Closest.positive (h : Closest a z c) (out : z ∉ window a) : 0 < |z-c| :=
  abs_pos.mpr (sub_ne_zero.mpr (fun e ↦ out (e.symm ▸ h.mem)))

def invLineCost (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), ‖iteratedDeriv j (fun x : ℝ ↦ x⁻¹) 1‖

theorem invLineCost_nonneg (m : ℕ) : 0 ≤ invLineCost m :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem derivative_inverse {x : ℝ} (p : x ≠ 0) (j : ℕ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ t⁻¹) x‖ * |x|^(j+1) =
      ‖iteratedDeriv j (fun t : ℝ ↦ t⁻¹) 1‖ := by
  have s : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t⁻¹) (x*1) :=
    contDiffAt_id.inv (by simpa using p)
  have e := zoom_jet x s j
  rw [mul_one] at e
  have lhs : (fun t : ℝ ↦ (x*t)⁻¹) = fun t : ℝ ↦ x⁻¹ • t⁻¹ := by
    funext t
    rw [mul_inv, smul_eq_mul]
  rw [lhs, iteratedDeriv_fun_const_smul_field] at e
  apply_fun (fun y : ℝ ↦ x • y) at e
  rw [smul_inv_smul₀ p] at e
  rw [e, norm_smul, norm_smul, norm_pow, Real.norm_eq_abs x, pow_succ]
  ring

theorem inv_line (p : 0 < ρ) (le : ρ ≤ 1) (l : ∀ t ∈ window a, ρ ≤ |t-z|) (m : ℕ) :
    Bound (window a) m (fun t ↦ (t-z)⁻¹) (invLineCost m / ρ^(m+1)) := by
  have nz (x) (hx : x ∈ window a) := abs_pos.mp (p.trans_le (l x hx))
  refine ⟨fun x hx ↦ (contDiffAt_id.sub contDiffAt_const).inv (nz x hx),
    div_nonneg (invLineCost_nonneg _) (by positivity), ?_⟩
  intro x hx j hj
  rw [iteratedDeriv_comp_sub_const j (fun t : ℝ ↦ t⁻¹) z, le_div_iff₀ (by positivity)]
  have k := (pow_le_pow_of_le_one p.le le (Nat.succ_le_succ hj)).trans
    (pow_le_pow_left₀ p.le (l x hx) _)
  apply (mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans
  rw [derivative_inverse (nz x hx)]
  exact Finset.single_le_sum (f := fun i ↦ ‖iteratedDeriv i (fun t : ℝ ↦ t⁻¹) 1‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))

theorem absorb_line (p : 0 < ρ) (le : ρ ≤ 1) (l : ∀ x ∈ window a, ρ ≤ |x-z|)
    (h : Bound (window a) m f (B*ρ^(m+1))) :
    Bound (window a) m (fun t ↦ (t-z)⁻¹ • f t) (2^m * invLineCost m * B) := by
  have b := (inv_line p le l m).smul h
  rwa [show (2:ℝ)^m * (invLineCost m / ρ^(m+1)) * (B*ρ^(m+1)) =
    2^m * invLineCost m * B by field_simp] at b

end Submersion.Interval.Fractions
