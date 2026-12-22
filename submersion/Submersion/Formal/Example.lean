module

public import Submersion.Formal.Borel

/-!
# Zero coefficient germs need not give a zero uniform germ

Compactly supported coefficient functions are individually zero
near the origin. Their centers tend to the origin, and Borel
realization makes the resulting series an actual joint Taylor image.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries Metric

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem moving_bumps (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [Nontrivial P] :
    ∃ (p : ℕ → P) (b : ℕ → P → ℝ), Tendsto p atTop (𝓝 0) ∧
      (∀ n, ContDiff ℝ ∞ (b n)) ∧ (∀ n, b n =ᶠ[𝓝 0] 0) ∧ ∀ n, b n (p n) = 1 := by
  obtain ⟨v, ne⟩ := exists_ne (0:P)
  let p (n : ℕ) := (1/((n:ℝ)+1)) • v
  have tends : Tendsto p atTop (𝓝 0) := by
    simpa [p] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  have pos (n) : 0 < ‖p n‖ :=
    norm_pos_iff.mpr (smul_ne_zero (by positivity : (1/((n:ℝ)+1)) ≠ 0) ne)
  let b (n) : ContDiffBump (p n) :=
    ⟨‖p n‖/2/2, ‖p n‖/2, half_pos (half_pos (pos n)), half_lt_self (half_pos (pos n))⟩
  refine ⟨p, fun n ↦ b n, tends, fun n ↦ (b n).contDiff, ?_, ?_⟩
  · intro n
    apply notMem_tsupport_iff_eventuallyEq.mp
    rw [(b n).tsupport_eq, mem_closedBall, dist_zero_left]
    exact not_le.mpr (half_lt_self (pos n))
  · exact fun n ↦ (b n).eventuallyEq_one.eq_of_nhds

theorem coefficient_germs [Nontrivial P] (d : ℕ) [NeZero d] :
    ∃ F : Smooth (Coord d × P),
      (∀ m, (fun y ↦ coeff m (joint d P F y)) =ᶠ[𝓝 0] 0) ∧
      germ (𝓝 0) F ∉ extended d P := by
  obtain ⟨p, b, tends, sb, zero, high⟩ := moving_bumps P
  let B (y : P) : Series d := fun m ↦ b m.degree y
  have reg : Regular univ B := fun m ↦ (sb m.degree).contDiffOn
  obtain ⟨F, eq⟩ := realize univ_mem reg
  refine ⟨F, ?_, ?_⟩
  · intro m
    filter_upwards [eq, zero m.degree] with y hy hz
    rw [hy]
    exact hz
  intro mem
  rw [← uniform_kernel, RingHom.mem_ker, jointMap_zero] at mem
  obtain ⟨n, h, z⟩ := (tends.eventually (eq.and mem)).exists
  let m : Index d := Finsupp.single 0 n
  have deg : m.degree = n := Finsupp.degree_single _ _
  have e : coeff m (B (p n)) = 0 := by rw [← h, z, coeff_zero]
  change b m.degree (p n) = 0 at e
  rw [deg, high] at e
  exact one_ne_zero e

end Submersion.Formal
