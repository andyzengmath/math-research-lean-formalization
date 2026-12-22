module

public import Submersion.Interval.Preparation.Boundary

/-!
# Detecting a real or conjugate factor

When the order is one the sign change gives a real root. At higher
orders the zero is taken in the finite extension, with its imaginary
part reflected if necessary.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a B e c r d : ℝ} {f : ℝ → ℝ} {n k : ℕ}

def Root (n k : ℕ) (f : ℝ → ℝ) (d : ℝ) : Prop :=
  (∃ z ∈ box d, f z = 0) ∨
  (2 ≤ k ∧ ∃ z ∈ box d, ∃ b ∈ Ioo (0 : ℝ) d, normal n f z b = 0)

theorem sign_test {x y u : ℝ} (l : |x - -u| < |-u|) (h : |y - u| < |u|) :
    (0:ℝ) ∈ uIcc x y := by
  rw [abs_neg] at l
  rw [mem_uIcc]
  rcases le_total 0 u with e | e
  · rw [abs_of_nonneg e] at l h
    exact Or.inl ⟨by linarith [(abs_lt.mp l).2], by linarith [(abs_lt.mp h).1]⟩
  rw [abs_of_nonpos e] at l h
  exact Or.inr ⟨by linarith [(abs_lt.mp h).2], by linarith [(abs_lt.mp l).1]⟩

theorem real_root (bf : Bound (box a) n f B) (hn : 0 < n) (pr : 0 < r) (ra : r < a)
    (c : ℝ) (close : ∀ z : ℂ, ‖z‖ = r → ‖extend n f z - c*z‖ < ‖(c:ℂ)*z‖)
    (rd : r < d) : ∃ z ∈ box d, f z = 0 := by
  have near (t : ℝ) (e : |t| = r) : |f t - c*t| < |c*t| := by
    have b := close t (by rw [norm_real, Real.norm_eq_abs, e])
    cases n with
    | zero => omega
    | succ n =>
      rwa [extend, ofReal_re, ofReal_im, normal_real, ← ofReal_mul,
        ← ofReal_sub, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at b
  have pos := near r (abs_of_pos pr)
  have neg := near (-r) (by rw [abs_neg, abs_of_pos pr])
  rw [mul_neg] at neg
  have sub {b : ℝ} (rb : r < b) : uIcc (-r) r ⊆ box b := by
    rw [uIcc_of_le (by linarith : -r ≤ r)]
    exact Icc_subset_Ioo (neg_lt_neg rb) rb
  obtain ⟨z, hz, eq⟩ := intermediate_value_uIcc (bf.on.continuousOn.mono (sub ra))
    (sign_test neg pos)
  exact ⟨z, sub rd hz, eq⟩

theorem root_of_zero (hk : 2 ≤ k) (hn : 0 < n) {z : ℂ} (hd : ‖z‖ < d)
    (zero : extend n f z = 0) : Root n k f d := by
  have h := real_mem hd
  have b := z.abs_im_le_norm.trans_lt hd
  unfold extend at zero
  rcases lt_trichotomy z.im 0 with neg | eq | pos
  · rw [abs_of_neg neg] at b
    refine Or.inr ⟨hk, z.re, h, -z.im, ⟨neg_pos.mpr neg, b⟩, ?_⟩
    rw [normal_neg, zero, map_zero]
  · cases n with
    | zero => omega
    | succ n =>
      rw [eq, normal_real, ofReal_eq_zero] at zero
      exact Or.inl ⟨z.re, h, zero⟩
  · rw [abs_of_pos pos] at b
    exact Or.inr ⟨hk, z.re, h, z.im, ⟨pos, b⟩, zero⟩

theorem detect (B : ℝ) (hk : 0 < k) (hn : k < n) (pc : 0 < c) (hd : 0 < d)
    (da : d ≤ a) (sm : d ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ ∀ f : ℝ → ℝ, Bound (box a) n f B →
      LowerSmall k e f → c ≤ ‖cut 0 k f 0‖ → Root n k f d := by
  obtain ⟨r, hr, e, pe, tol⟩ := tolerance n k B pc hd
  have ra := hr.2.trans_le da
  refine ⟨e, pe, ?_⟩
  intro f bf low big
  have close (z : ℂ) (hz : ‖z‖ = r) :
      ‖extend n f z - (cut 0 k f 0 : ℂ) * z^k‖ < ‖(cut 0 k f 0 : ℂ) * z^k‖ := by
    refine (approx bf hn pe.le low (hz.trans_lt ra) (hz.le.trans (hr.2.le.trans sm))).trans_lt ?_
    rw [norm_mul, norm_real, norm_pow, hz]
    exact tol.trans_le (mul_le_mul_of_nonneg_right big (pow_nonneg hr.1.le k))
  by_cases one : k = 1
  · subst k
    simp only [pow_one] at close
    exact Or.inl (real_root bf (by omega) hr.1 ra _ close hr.2)
  obtain ⟨z, hz, eq⟩ := perturbed_root hr.1 hk _ (fun _ h ↦
    ext_cont bf le_rfl (real_mem (h.trans_lt ra))) close
  exact root_of_zero (by omega) (by omega) (hz.trans_lt hr.2) eq

end Submersion.Interval.Local.Preparation
