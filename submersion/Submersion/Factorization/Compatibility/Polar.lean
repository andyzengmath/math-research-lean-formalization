module

public import Submersion.Factorization.Compatibility.Motion
public import Submersion.Factorization.Compatibility.Products

/-!
# Pointwise compatibility for smooth polar data

The estimates use the norms of the derivatives at a single point.
The directions only need to be defined smoothly on the puncture.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compatibility

open Lift

variable {p q : ℕ} {δ x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ} {h : ℝ → ℝ}
  {a : Fin p → ℝ} {b : Fin q → ℝ}

structure Form (F : Fin p → Fin q → ℝ → ℝ) (δ : ℝ)
    (h : ℝ → ℝ) (n : Fin p → ℝ → ℝ) (m : Fin q → ℝ → ℝ) : Prop where
  left : Motion δ n
  right : Motion δ m
  radial : ContDiffOn ℝ ∞ h (Ioo 0 δ)
  pos : ∀ t ∈ Ioo 0 δ, 0 < h t
  split : ∀ t ∈ Ioo 0 δ, ∀ i j, F i j t = h t * n i t * m j t

theorem of_polar (d : Polar F δ n m) : Form F δ (mag F) n m :=
  ⟨⟨d.left, d.left_unit⟩, ⟨d.right, d.right_unit⟩, mag_smooth d.curve,
    fun _ hx ↦ mag_pos d.curve hx, d.split⟩

theorem Form.entry (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) (i j) :
    ContDiffAt ℝ ∞ (F i j) x := by
  have r := isOpen_Ioo.mem_nhds hx
  apply (((d.radial.contDiffAt r).mul ((d.left.smooth i).contDiffAt r)).mul
    ((d.right.smooth j).contDiffAt r)).congr_of_eventuallyEq
  filter_upwards [r] with t ht
  exact d.split _ ht i j

theorem Form.magnitude (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) : mag F x = h x := by
  have e : energy F x = h x ^ 2 := by
    simp only [energy, d.split _ hx, mul_pow, ← Finset.mul_sum, d.right.unit _ hx,
      d.left.unit _ hx, mul_one]
  rw [mag, e, Real.sqrt_sq (d.pos _ hx).le]

theorem Form.bound (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) (k : ℕ)
    (ua : ∑ i, a i ^ 2 ≤ 1) (ub : ∑ j, b j ^ 2 ≤ 1) :
    |iteratedDeriv k (fun t ↦ h t * component n a t * component m b t) x| ≤ cost F k x := by
  have e : test F a b =ᶠ[𝓝 x] fun t ↦ h t * component n a t * component m b t :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ ht ↦ test_value (d.split _ ht) a b
  rw [← e.iteratedDeriv_eq]
  exact test_bound k (fun i j ↦ (d.entry hx i j).of_le (by simp)) ua ub

theorem Form.first_bound (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) :
    |deriv h x| ≤ cost F 1 x ∧ h x * speed n x ≤ cost F 1 x ∧
      h x * speed m x ≤ cost F 1 x := by
  have t := d.bound hx 1 (d.left.axis_bound hx) (d.right.axis_bound hx)
  have l := d.bound hx 1 (d.left.tangent_bound hx) (d.right.axis_bound hx)
  have r := d.bound hx 1 (d.left.axis_bound hx) (d.right.tangent_bound hx)
  simp only [first (d.radial.contDiffAt (isOpen_Ioo.mem_nhds hx))
    (d.left.regular hx _) (d.right.regular hx _),
    (d.left.axis_jet hx).1, (d.left.axis_jet hx).2,
    (d.right.axis_jet hx).1, (d.right.axis_jet hx).2,
    (d.left.tangent_jet hx).1, (d.left.tangent_jet hx).2,
    (d.right.tangent_jet hx).1, (d.right.tangent_jet hx).2, mul_zero,
    mul_one, zero_add, add_zero] at t l r
  exact ⟨t, (le_abs_self _).trans l, (le_abs_self _).trans r⟩

theorem Form.mixed_bound (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) :
    2 * h x * speed n x * speed m x ≤ cost F 2 x := by
  have t := d.bound hx 2 (d.left.tangent_bound hx) (d.right.tangent_bound hx)
  rw [second (d.radial.contDiffAt (isOpen_Ioo.mem_nhds hx))
    (d.left.regular hx _) (d.right.regular hx _),
    (d.left.tangent_jet hx).1, (d.left.tangent_jet hx).2,
    (d.right.tangent_jet hx).1, (d.right.tangent_jet hx).2] at t
  exact le_trans (by ring_nf; exact le_abs_self _) t

end Submersion.Factorization.Compatibility
