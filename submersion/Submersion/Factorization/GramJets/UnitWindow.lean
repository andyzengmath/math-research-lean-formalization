module

public import Submersion.Factorization.GramJets.Repair

/-!
# A smooth Gram lift in unit coordinates

The polynomial bound precedes the input curve and its rank. The
order-2m Taylor repair gives an exact smooth factor throughout the
window and simultaneous estimates through order m at zero.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local Interval.Fractions Interval.Local.Rational

variable {p m k : ℕ} {x r : ℝ} {G : ℝ → Op p}

def RegularAt (G : ℝ → Op p) (k : ℕ) (y : ℝ) : Prop :=
  ContDiffAt ℝ ∞ G y ∧ PSD (entries (G y)) ∧ rank (entries (G y)) = k

def RankWindow (G : ℝ → Op p) (k : ℕ) (x r : ℝ) : Prop :=
  ∀ t ∈ window r, ∀ᶠ y in 𝓝 (x+t), RegularAt G k y

def scaled (G : ℝ → Op p) (x r t : ℝ) := entries (G (x+r*t))

theorem RankWindow.smooth (s : RankWindow G k x r) : SmoothWindow G x r :=
  fun t ht ↦ (s t ht).self_of_nhds.1

theorem RankWindow.center (s : RankWindow G k x r) (pr : 0 < r) :
    ∀ᶠ y in 𝓝 x, RegularAt G k y := by
  simpa using s 0 ⟨by linarith, pr.le⟩

theorem RankWindow.rescale (s : RankWindow G k x r) (pr : 0 < r) :
    ∀ t ∈ window 1, ∀ᶠ u in 𝓝 t, Stable (scaled G x r) k u := by
  intro t ht
  have h : ContDiff ℝ ∞ (fun u ↦ x+r*u) := by fun_prop
  filter_upwards [h.continuous.continuousAt.tendsto.eventually
    (s _ (scaled_mem pr ht))] with u hu
  exact ⟨(coordinates p).contDiff.contDiffAt.comp u (hu.1.comp u h.contDiffAt), hu.2⟩

theorem RankWindow.nonzero (s : RankWindow G k x r) (pr : 0 < r) (pk : 0 < k) : G x ≠ 0 := by
  intro zero
  have rk := (s.center pr).self_of_nhds.2.2
  rw [zero] at rk
  change (0 : Matrix (Fin p) (Fin p) ℝ).rank = k at rk
  rw [Matrix.rank_zero] at rk
  omega

theorem unit_window (p m : ℕ) (pm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : ℝ → Op p) (x r : ℝ) (k : ℕ), 0 < r → 0 < k →
      RankWindow G k x r →
      ∃ C : ℝ → Mat p (2*p), (∀ t ∈ window 1, LiftAt (scaled G x r) C t) ∧
        ∀ j ≤ m, ‖iteratedDeriv j C 0‖ ≤ K * √(energy G x r (2*m)) := by
  obtain ⟨A, a, get⟩ := polynomial_approximation p m
  have cost := correctionCost_pos p
  refine ⟨A + (m.factorial : ℝ) * (correctionCost p * 2), by positivity, ?_⟩
  intro G x r k pr pk s
  let M := fun t ↦ entries (repair G x r (2*m) t)
  let E := energy G x r (2*m)
  have pd : 0 < 2*m := by omega
  have pe : 0 < E := energy_pos pr s.smooth pd (s.nonzero pr pk)
  have pol : PolyMatrix M := by
    intro i j
    obtain ⟨P, _, e⟩ := polynomial_entry G x r (2*m) i j
    exact ⟨P, e⟩
  have diag : Diagonal m M := fun i ↦ polynomial_entry G x r (2*m) i i
  have pos : ∀ t, PSD (M t) := repair_psd pr s.smooth ((s.center pr).mono fun _ h ↦ h.2.1)
    (fun _ ht ↦ (s _ (scaled_mem pr ht)).self_of_nhds.2.1) pm
  have small (t) (ht : t ∈ window 1) (i) : M t i i ≤ 3 * E :=
    (le_abs_self _).trans ((entry_le _ _ _).trans (repair_bound pr s.smooth _ ht))
  obtain ⟨Q, q, eq, b⟩ := get E pe M pol pos diag small
  have at0 : gram (Q 0) = scaled G x r 0 := by
    rw [eq, scaled, mul_zero, add_zero]
    unfold M
    rw [repair_zero G x r pd]
  have err : ∀ᶠ t in 𝓝 (0:ℝ), Error (2 * √E * |t|^m) (scaled G x r t) (gram (Q t)) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with t ht
    rw [eq]
    exact repair_error pr s.smooth ht pm
  obtain ⟨C, l, bound⟩ := center_lift (s.rescale pr) q at0 (by positivity) err
  refine ⟨C, l, fun j hj ↦ (bound j hj).trans ?_⟩
  exact (add_le_add (b.jets.2 0 (by simp [window]) j hj) le_rfl).trans_eq (by unfold E; ring)

end Submersion.Factorization.GramJets
