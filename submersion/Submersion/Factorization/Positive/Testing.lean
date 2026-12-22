module

public import Submersion.Factorization.Positive.Point
public import Submersion.Factorization.Positive.Taylor
public import Submersion.Factorization.Positive.Envelope

/-!
# Turning the operator bounds into scalar quartic tests

Evaluation on a fixed vector is a bounded linear readout of the
operator. Each scalar test is the square of the corresponding
coordinate of the square root on the puncture.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace
open Submersion.Interval.Local Submersion.Interval.Local.Preparation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def jet (w : ℝ → H) (x : ℝ) : Jet H :=
  ⟨w x, deriv w x, deriv (deriv w) x, deriv (deriv (deriv w)) x,
    deriv (deriv (deriv (deriv w))) x⟩

structure Root (U : Set ℝ) (G : ℝ → H →L[ℝ] H) (w : ℝ → H) : Prop where
  op : IsOpen U
  original : ContDiffOn ℝ ∞ G U
  smooth : ContDiffOn ℝ ∞ w U
  nz : ∀ x ∈ U, w x ≠ 0
  eq : ∀ x ∈ U, ∀ e, G x e = ⟪w x, e⟫_ℝ • w x

def probe (e : H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
  (innerSL ℝ e).comp (ContinuousLinearMap.apply ℝ H e)

def sample (G : ℝ → H →L[ℝ] H) (e : H) (x : ℝ) := fun t ↦ (probe e ∘ G) (x+t)

theorem probe_le (e : H) (T : H →L[ℝ] H) : ‖probe e T‖ ≤ ‖T‖ * ‖e‖^2 := by
  change ‖⟪e, T e⟫_ℝ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (T.le_opNorm e) (norm_nonneg _)).trans_eq (by ring)

variable {G : ℝ → H →L[ℝ] H} {U : Set ℝ} {w : ℝ → H} {x L : ℝ}

theorem Root.probe_eq (h : Root U G w) (hx : x ∈ U) (e : H) :
    probe e (G x) = ⟪w x, e⟫_ℝ^2 := by
  change ⟪e, G x e⟫_ℝ = _
  rw [h.eq x hx, real_inner_smul_right, real_inner_comm (w x) e, sq]

theorem Root.size (h : Root U G w) (hx : x ∈ U) : ‖w x‖^2 ≤ ‖G x‖ := by
  have b := probe_le (w x) (G x)
  rw [h.probe_eq hx, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq] at b
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr (h.nz x hx)))
  simpa only [sq] using b

def Window (U : Set ℝ) (x : ℝ) := ∀ t ∈ box ‖x‖, x+t ∈ U

theorem sample_bound (h : Root U G w) (window : Window U x) (cost : Cost G x L) (e : H) :
    Bound (box ‖x‖) 4 (sample G e x) (‖x‖^4 * (L^2 * ‖e‖^2) / 4) := by
  have s : ContDiffOn ℝ ∞ (sample G e x) (box ‖x‖) :=
    ((probe e).contDiff.comp_contDiffOn h.original).comp
      (contDiffOn_const.add contDiffOn_id) (show MapsTo (fun t ↦ x+t) (box ‖x‖) U from
        fun _ ht ↦ window _ ht)
  refine ⟨fun _ ht ↦ s.contDiffAt (isOpen_Ioo.mem_nhds ht), by positivity, ?_⟩
  intro t ht j hj
  have small : ‖t‖ < ‖x‖ := by
    rw [Real.norm_eq_abs t]
    exact abs_lt.mpr ht
  have near : ‖x+t‖ ≤ 2*‖x‖ := (norm_add_le _ _).trans (by linarith)
  unfold sample
  simp only [iteratedDeriv_comp_const_add]
  rw [linear_jet (probe e)
    (h.original.contDiffAt (h.op.mem_nhds (window _ ht)))]
  exact (probe_le e _).trans ((mul_le_mul_of_nonneg_right (cost j hj _ near)
    (sq_nonneg _)).trans_eq (by ring))

theorem Root.coeff (h : Root U G w) (hx : x ∈ U) (e : H) (j : ℕ) :
    iteratedDeriv j (sample G e x) 0 =
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        ⟪iteratedDeriv i w x, e⟫_ℝ * ⟪iteratedDeriv (j-i) w x, e⟫_ℝ := by
  let v : ℝ → ℝ := innerSL ℝ e ∘ w
  have eq : probe e ∘ G =ᶠ[𝓝 x] fun t ↦ v t * v t := by
    filter_upwards [h.op.eventually_mem hx] with t ht
    change probe e (G t) = ⟪e, w t⟫_ℝ * ⟪e, w t⟫_ℝ
    rw [h.probe_eq ht, real_inner_comm (w t) e, sq]
  have sw := h.smooth.contDiffAt (h.op.mem_nhds hx)
  have sv : ContDiffAt ℝ j v x := ((innerSL ℝ e).contDiff.contDiffAt.comp x sw).of_le (by simp)
  have eval (i) : iteratedDeriv i v x = ⟪iteratedDeriv i w x, e⟫_ℝ :=
    (linear_jet (innerSL ℝ e) sw i).trans (real_inner_comm _ _)
  unfold sample
  simp only [iteratedDeriv_comp_const_add, add_zero]
  rw [eq.iteratedDeriv_eq,
    iteratedDeriv_fun_mul sv sv]
  simp only [eval]

theorem repaired_identity (h : Root U G w) (hx : x ∈ U) (e : H) (t A : ℝ) :
    iteratedDeriv 0 (sample G e x) 0 / (Nat.factorial 0 : ℝ) * t^4 +
    iteratedDeriv 1 (sample G e x) 0 / (Nat.factorial 1 : ℝ) * t^3 +
    iteratedDeriv 2 (sample G e x) 0 / (Nat.factorial 2 : ℝ) * t^2 +
    iteratedDeriv 3 (sample G e x) 0 / (Nat.factorial 3 : ℝ) * t + A =
      quartic ⟪(jet w x).value, e⟫_ℝ ⟪(jet w x).velocity, e⟫_ℝ
        ⟪(jet w x).acceleration, e⟫_ℝ ⟪(jet w x).third, e⟫_ℝ A t := by
  simp only [h.coeff hx e, quartic, jet, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose, Nat.factorial, iteratedDeriv_succ]
  ring

theorem fourth_identity (h : Root U G w) (hx : x ∈ U) (e : H) :
    iteratedDeriv 4 (sample G e x) 0 / (Nat.factorial 4 : ℝ) = (jet w x).fourthForm e := by
  simp only [h.coeff hx e, Jet.fourthForm, jet, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose, Nat.factorial, iteratedDeriv_succ]
  ring

theorem Root.bounds (h : Root U G w) (hx : x ∈ U) (window : Window U x)
    (cost : Cost G x L) (p : 0 < L) (nz : x ≠ 0) (small : ‖x‖ ≤ 1) :
    (jet w x).Bounds L := by
  have r := norm_pos_iff.mpr nz
  have mem := center_mem r
  refine ⟨h.nz x hx, p, ?_, ?_⟩
  · intro e t
    have b := sample_bound h window cost e
    have pos (y) (hy : y ∈ box ‖x‖) : 0 ≤ sample G e x y := by
      rw [sample, Function.comp_apply, h.probe_eq (window y hy)]
      positivity
    have le := repair r small (by positivity) b pos t
    rw [cut_diag b mem (by decide : 0 ≤ 4), cut_diag b mem (by decide : 1 ≤ 4),
      cut_diag b mem (by decide : 2 ≤ 4), cut_diag b mem (by decide : 3 ≤ 4),
      repaired_identity h hx e] at le
    exact le
  · intro e
    have b := sample_bound h window cost e
    have le := fourth_cut r small (by positivity) b
    rwa [cut_diag b mem le_rfl, fourth_identity h hx e] at le

end Submersion.Factorization.Positive
