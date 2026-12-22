module

public import Submersion.Interval.Preparation.Root
public import Submersion.Interval.Preparation.Jets

/-!
# An almost analytic extension of fixed finite order

Only the normal Taylor polynomial at the real part is used.
Multiplication by the coordinate commutes with the extension up to
one explicit top-order term.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a x b B : ℝ} {f : ℝ → ℝ} {n m : ℕ}

def normal (n : ℕ) (f : ℝ → ℝ) (x b : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, (cut x j f x : ℂ) * ((b : ℂ) * I)^j

def extend (n : ℕ) (f : ℝ → ℝ) (z : ℂ) := normal n f z.re z.im

theorem normal_zero (f : ℝ → ℝ) (x b) : normal 0 f x b = 0 := by simp [normal]

theorem normal_last (n : ℕ) (f : ℝ → ℝ) (x b) :
    normal (n+1) f x b = normal n f x b + (cut x n f x : ℂ) * ((b : ℂ) * I)^n :=
  Finset.sum_range_succ _ _

theorem normal_first (n : ℕ) (f : ℝ → ℝ) (x b) :
    normal (n+1) f x b = (f x : ℂ) + (b : ℂ) * I * normal n (divided x f) x b := by
  unfold normal
  rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
  simp only [cut_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [cut_first, pow_succ]
  ring

theorem normal_real (n : ℕ) (f : ℝ → ℝ) (x) : normal (n+1) f x 0 = (f x : ℂ) := by
  simp [normal_first]

theorem normal_neg (n : ℕ) (f : ℝ → ℝ) (x b) :
    normal n f x (-b) = (starRingEnd ℂ) (normal n f x b) := by
  simp [normal, map_sum, map_pow, conj_I, conj_ofReal]

theorem ext_cont (bf : Bound (box a) m f B) (le : n ≤ m)
    {z : ℂ} (h : z.re ∈ box a) : ContinuousAt (extend n f) z := by
  unfold extend normal
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro j hj
  have c := (cut_continuous bf ((Finset.mem_range.mp hj).le.trans le)).continuousAt
    (isOpen_Ioo.mem_nhds h)
  exact (continuous_ofReal.continuousAt.comp (c.comp continuous_re.continuousAt)).tendsto.mul
    (by fun_prop : ContinuousAt (fun y : ℂ ↦ ((y.im : ℂ) * I)^j) z).tendsto

theorem normal_bound (bf : Bound (box a) m f B) (le : n ≤ m)
    (hx : x ∈ box a) (hb : |b| ≤ 1) : ‖normal n f x b‖ ≤ n * B := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖(cut x j f x : ℂ) * ((b : ℂ) * I)^j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, B := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [norm_mul, norm_pow, norm_real, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs b]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) hb)).trans
          (cut_val bf hx hx ((Finset.mem_range.mp hj).le.trans le))
    _ = _ := by simp

theorem normal_product (sf : ContDiffOn ℝ ∞ f (box a)) (ha : 0 < a)
    (hx : x ∈ box a) (b : ℝ) (n : ℕ) :
    normal (n+1) f x b = (f 0 : ℂ) + (x : ℂ) * normal (n+1) (divided 0 f) x b +
      (b : ℂ) * I * normal n (divided 0 f) x b := by
  let g := divided 0 f
  have val (y) (hy : y ∈ box a) : f y = f 0 + (y-0) * g y := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (sub_eq_smul sf (center_mem ha) hy)
  have shift (j) := cut_affine sf (divided_smooth sf (center_mem ha)) val hx j x hx
  have key (j) : (cut x (j+1) f x : ℂ) * ((b : ℂ) * I)^(j+1) =
      (x : ℂ) * ((cut x (j+1) g x : ℂ) * ((b : ℂ) * I)^(j+1)) +
      (b : ℂ) * I * ((cut x j g x : ℂ) * ((b : ℂ) * I)^j) := by
    rw [shift, sub_zero, ofReal_add, ofReal_mul, pow_succ]
    ring
  change normal (n+1) f x b = (f 0 : ℂ) + (x : ℂ) * normal (n+1) g x b +
    (b : ℂ) * I * normal n g x b
  unfold normal
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j ↦
    (cut x j g x : ℂ) * ((b : ℂ) * I)^j) n]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, cut_zero, pow_zero, mul_one]
  rw [val x hx, ofReal_add, ofReal_mul, sub_zero]
  ring

theorem extend_shift (sf : ContDiffOn ℝ ∞ f (box a)) (ha : 0 < a)
    {z : ℂ} (hx : z.re ∈ box a) (n : ℕ) :
    extend (n+1) f z = (f 0 : ℂ) + z * extend n (divided 0 f) z +
      (z.re : ℂ) * (cut z.re n (divided 0 f) z.re : ℂ) * ((z.im : ℂ) * I)^n := by
  unfold extend
  rw [normal_product sf ha hx, normal_last]
  linear_combination normal n (divided 0 f) z.re z.im * z.re_add_im

end Submersion.Interval.Local.Preparation
