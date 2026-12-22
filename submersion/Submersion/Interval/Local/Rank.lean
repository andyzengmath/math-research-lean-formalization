module

public import Submersion.Interval.Local.LinearDivision

/-!
# Closed rank conditions for tuples of continuous functionals

A finite output identifies the cardinal rank with the natural rank.
The rank bound therefore persists at a center where a common scalar
factor has been canceled.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

open Module

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {d r : ℕ} {a z : ℝ} {X : ℝ → Rows H d}

def asOperator : Rows H d →L[ℝ] H →L[ℝ] (Fin d → ℝ) :=
  let L : Rows H d →ₗ[ℝ] H →L[ℝ] (Fin d → ℝ) :=
    { toFun := ContinuousLinearMap.pi
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  L.mkContinuous 1 fun Y ↦ by
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    exact ((Y i).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm Y i) (norm_nonneg _))

theorem rank_closed (d r : ℕ) : IsClosed {Y : Rows H d | rowRank Y ≤ r} := by
  have op := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := H) (F := Fin d → ℝ) (r+1)
    ).preimage asOperator.continuous
  rw [← isOpen_compl_iff]
  convert op using 1
  ext Y
  change (¬rowRank Y ≤ r) ↔ ((r+1:ℕ) : Cardinal) ≤
    Module.rank ℝ (LinearMap.range (ContinuousLinearMap.pi Y).toLinearMap)
  rw [← Module.finrank_eq_rank, Nat.cast_le]
  exact not_le

theorem divided_rank [CompleteSpace H] (s : ContDiffOn ℝ ∞ X (box a)) (hz : z ∈ box a)
    (zero : X z = 0) (rk : ∀ t ∈ box a, rowRank (X t) ≤ r) :
    ∀ t ∈ box a, rowRank (divided z X t) ≤ r := by
  have off (t) (ht : t ∈ box a) (ne : t ≠ z) : rowRank (divided z X t) ≤ r := by
    have eq := sub_eq_smul s hz ht
    rw [zero, sub_zero] at eq
    have h := (Assembly.rank_scale (t-z)⁻¹ (X t)).trans (rk t ht)
    rwa [eq, inv_smul_smul₀ (sub_ne_zero.mpr ne)] at h
  intro t ht
  by_cases ne : t = z
  · subst t
    have c := (divided_smooth s hz).contDiffAt (isOpen_Ioo.mem_nhds hz)
    apply (rank_closed d r).mem_of_tendsto
      (c.continuousAt.continuousWithinAt (s := {z}ᶜ))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.eventually_mem hz)] with y hy mem
    exact off y mem hy
  · exact off t ht ne

end Submersion.Interval.Local
