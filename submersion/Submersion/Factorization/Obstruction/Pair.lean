module

public import Submersion.Factorization.Obstruction.Projection
public import Submersion.Factorization.Obstruction.Amplitude

/-!
# No pair of first-order vector factors on any punctured tail
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Compatibility Lift

variable {p q : ℕ} {F : Fin p → Fin q → ℝ → ℝ} {δ x : ℝ}
  {n a : Fin p → ℝ → ℝ} {m b : Fin q → ℝ → ℝ}

theorem amplitude_deriv (u : Motion δ n) (hx : x ∈ Ioo 0 δ)
    (s : ∀ i, DifferentiableAt ℝ (a i) x)
    (e : ∀ᶠ t in 𝓝 x, ∀ i, a i t = amplitude n a t * n i t) :
    DifferentiableAt ℝ (amplitude n a) x ∧ |deriv (amplitude n a) x| ≤ variation a x ∧
      |amplitude n a x| * speed n x ≤ variation a x := by
  have d : DifferentiableAt ℝ (amplitude n a) x :=
    DifferentiableAt.fun_sum fun i _ ↦ (dh (u.smooth i) hx).differentiableAt.fun_mul (s i)
  have rule (v : Fin p → ℝ) :
      deriv (component a v) x = deriv (amplitude n a) x * component n v x +
        amplitude n a x * deriv (component n v) x := by
    have eq : component a v =ᶠ[𝓝 x] fun t ↦ amplitude n a t * component n v t := by
      filter_upwards [e] with t ht
      rw [component, component, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ht, mul_left_comm]
    rw [eq.deriv_eq, deriv_fun_mul d ((u.regular hx _).differentiableAt (by simp))]
  have ax := test_deriv_bound s (u.axis_bound hx)
  have tr := test_deriv_bound s (u.tangent_bound hx)
  rw [rule, (u.axis_jet hx).1, (u.axis_jet hx).2, mul_one, mul_zero, add_zero] at ax
  rw [rule, (u.tangent_jet hx).1, (u.tangent_jet hx).2, mul_zero, zero_add, abs_mul,
    abs_of_nonneg (speed_nonneg _ _)] at tr
  exact ⟨d, ax, tr⟩

theorem no_pair (d : Form F δ height n m) (pd : 0 < δ)
    (sp : ∀ t ∈ Ioo 0 δ, speed n t = U t) (sq : ∀ t ∈ Ioo 0 δ, speed m t = V t)
    (sa : ∀ i, ContDiffAt ℝ 1 (a i) 0) (sb : ∀ j, ContDiffAt ℝ 1 (b j) 0)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, F i j t = a i t * b j t) : False := by
  obtain ⟨A, pa, ha⟩ := variation_near sa
  obtain ⟨B, pb, hb⟩ := variation_near sb
  have ea : A ≤ A+B := le_add_of_nonneg_right pb.le
  have eb : B ≤ A+B := le_add_of_nonneg_left pa.le
  apply no_bounded_pair (A := amplitude n a) (B := amplitude m b) (add_pos pa pb)
  filter_upwards [Ioo_mem_nhdsGT pd,
    eventually_nhdsWithin_of_eventually_nhds (ha.and hb),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e))] with t ht reg eq
  have near (y) (hy : y ∈ Ioo 0 δ) (hey : ∀ i j, F i j y = a i y * b j y) :=
    projected d hy hey
  have event := ((isOpen_Ioo.eventually_mem ht).and eq).mono
    (fun y h ↦ near _ h.1 (h.2 h.1.1))
  obtain ⟨dif, ra, la⟩ := amplitude_deriv d.left ht reg.1.1 (event.mono fun _ h ↦ h.2.1)
  have lb := (amplitude_deriv d.right ht reg.2.1 (event.mono fun _ h ↦ h.2.2)).2.2
  rw [sp _ ht] at la
  rw [sq _ ht] at lb
  exact ⟨⟨event.self_of_nhds.1, la.trans (reg.1.2.trans ea), lb.trans (reg.2.2.trans eb),
    dif⟩, ra.trans (reg.1.2.trans ea)⟩

theorem no_vector_pair (d : Form F δ height n m) (pd : 0 < δ)
    (sp : ∀ t ∈ Ioo 0 δ, speed n t = U t) (sq : ∀ t ∈ Ioo 0 δ, speed m t = V t)
    (A : ℝ → EuclideanSpace ℝ (Fin p)) (B : ℝ → EuclideanSpace ℝ (Fin q))
    (sa : ContDiffAt ℝ 1 A 0) (sb : ContDiffAt ℝ 1 B 0)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, F i j t = A t i * B t j) : False := by
  exact no_pair (a := fun i t ↦ A t i) (b := fun j t ↦ B t j) d pd sp sq
    (contDiffAt_euclidean.mp sa) (contDiffAt_euclidean.mp sb) e

end Submersion.Factorization.Obstruction
