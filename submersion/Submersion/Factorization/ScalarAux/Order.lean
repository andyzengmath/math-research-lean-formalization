module

public import Submersion.Factorization.ScalarAux.Cutoff
public import Submersion.Factorization.Bony.Theorems

/-!
# Extracting the local order of an exact norm

Only a high finite-order pair for the prescribed scalar energy is
used to determine the exponent. The curve being approximated can
have fewer derivatives than the extracted order.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

open Density MeasureTheory

variable {m l : ℕ} {v : ℝ → ℂ} {z : ℝ} {b : ℝ → ℝ}

def mass (v : ℝ → ℂ) (t : ℝ) := ‖v t‖ ^ 2

structure Profile (v : ℝ → ℂ) (z : ℝ) (l : ℕ) (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  positive : 0 < b z
  size : ∀ᶠ t in 𝓝 z, ‖v t‖ = ‖t-z‖^l * b t

theorem profile (s : ContDiff ℝ ∞ (mass v)) (c : HasCompactSupport (mass v))
    (ne : ¬ FlatAt (mass v) z) : ∃ l b, Profile v z l b := by
  unfold FlatAt at ne
  push Not at ne
  obtain ⟨j, hj⟩ := ne
  obtain ⟨u, su, eq⟩ := Bony.finite_pairs _ s c (fun _ ↦ sq_nonneg _) (0+j)
  have e : mass v = energy u := funext eq
  rw [e] at s hj
  have off : ¬ Deep (energy u) j z := fun h ↦ hj (h j (by omega))
  obtain ⟨l, w, _, _, sw, nz, ew⟩ := extract j 0 su s off
  obtain ⟨b, sb, eb⟩ := smooth_germ (u := fun t ↦ √(energy w t))
    ((sw.continuous.continuousAt.eventually_ne nz).mono fun _ h ↦ sw.contDiffAt.sqrt h)
  refine ⟨l, b, sb, ?_, ?_⟩
  · rw [eb.eq_of_nhds]
    exact Real.sqrt_pos.mpr ((energy_nonneg _ _).lt_of_ne nz.symm)
  filter_upwards [eb] with t ht
  have val : ‖v t‖^2 = ((t-z)^l)^2 * energy w t :=
    (congrFun e t).trans (energy_scale (w := w) (c := (t-z)^l) (fun i ↦ ew i t))
  have r := congrArg Real.sqrt val
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_pow] at r
  rwa [ht, Real.norm_eq_abs]

theorem Profile.isolated (p : Profile v z l b) :
    ∀ᶠ t in 𝓝 z, t ≠ z → mass v t ≠ 0 := by
  filter_upwards [p.size, p.smooth.continuous.continuousAt.eventually
    (lt_mem_nhds p.positive)] with t size pos ne
  unfold mass
  rw [size]
  exact pow_ne_zero _ (mul_ne_zero
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))) pos.ne')

theorem peel (s : ContDiff ℝ (↑(m+1)) v) (p : Profile v z (l+1) b) :
    ∃ w : ℝ → ℂ, ContDiff ℝ m w ∧ Profile w z l b ∧ ∀ t, v t = (t-z) • w t := by
  let w (x : ℝ) := ∫ t in Ioc (0:ℝ) 1, deriv v ((x-z)*t+z)
  have sw : ContDiff ℝ m w := by
    have d : ContDiff ℝ m (deriv v) := ContDiff.deriv' (by simpa using s)
    apply ContDiff.parametric_integral (f := fun x t ↦ deriv v ((x-z)*t+z))
      isCompact_Icc Ioc_subset_Icc_self (measure_Ioc_lt_top.ne)
    exact d.comp (by fun_prop : ContDiff ℝ m (fun a : ℝ × ℝ ↦ (a.1-z)*a.2+z))
  have zero : v z = 0 := norm_eq_zero.mp (by simpa using p.size.self_of_nhds)
  have e (x) : v x = (x-z) • w x := by
    by_cases h : x = z
    · simp [h, zero]
    have nz := sub_ne_zero.mpr h
    have r : ContDiff ℝ 1 v := s.of_le (by exact_mod_cast Nat.succ_pos m)
    obtain ⟨d, c⟩ := contDiff_one_iff_deriv.mp r
    have i := intervalIntegral.integral_deriv_eq_sub (a := z) (b := x)
      (fun t _ ↦ d t) (c.intervalIntegrable _ _)
    unfold w
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_add (deriv v) nz, mul_zero, zero_add,
      mul_one, sub_add_cancel, smul_inv_smul₀ nz, i, zero, sub_zero]
  refine ⟨w, sw, ⟨p.smooth, p.positive, ?_⟩, e⟩
  let g (t : ℝ) := ‖t-z‖^l * b t
  have eq : (fun t ↦ ‖w t‖) =ᶠ[𝓝[≠] z] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds p.size, self_mem_nhdsWithin]
      with t h ht
    rw [e, norm_smul, pow_succ', mul_assoc] at h
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show t ≠ z from ht))) h
  have cg : Continuous g := by have := p.smooth.continuous; unfold g; fun_prop
  have ez := tendsto_nhds_unique_of_eventuallyEq
    (sw.continuous.norm.continuousWithinAt (s := {z}ᶜ) (x := z))
    (cg.continuousWithinAt (s := {z}ᶜ) (x := z)) eq
  filter_upwards [eventually_nhdsWithin_iff.mp eq] with t ht
  by_cases ne : t = z
  · exact ne.symm ▸ ez
  exact ht ne

end Submersion.Factorization.ScalarAux
