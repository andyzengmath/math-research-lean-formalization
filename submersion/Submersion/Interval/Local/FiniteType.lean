module

public import Submersion.Interval.Local.LocalStep

/-!
# A scalar reduction of the general finite-type step

If uniform local factorization fails, retain just one scalar entry
of each bad input to obtain a common preparation interval. The proof
keeps each Hilbert space separate and applies the lower-rank theorem
after the required derivative orders are known.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {d r n : ℕ}

def radius (l : ℕ) : ℝ := ((l:ℝ)+2)⁻¹

theorem radius_mem (l : ℕ) : radius l ∈ Ioo (0:ℝ) 1 := by
  refine ⟨by unfold radius; positivity, ?_⟩
  exact inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)])

def UniformCase (d r n : ℕ) : Prop :=
  ∀ m D : ℕ, ∀ c : ℝ, 0 < c →
    ∃ s : ℕ, ∃ a ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), Bound (box 1) s X 1 →
      (∀ t ∈ box 1, rowRank (X t) ≤ r) →
      (∃ j ≤ D, c ≤ hsNorm (iteratedDeriv j X 0)) → Factors X n m a K

private def BadEntry (d r n m l : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (X : ℝ → Rows H d) (i : Fin d) (w : H), ‖w‖ ≤ 1 ∧ g = (fun x ↦ X x i w) ∧
      Bound (box 1) l X 1 ∧ (∀ t ∈ box 1, rowRank (X t) ≤ r) ∧
      ¬ Factors X n m (radius l) (l:ℝ)

private theorem entry_jet {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : ℝ → Rows H d} (s : ContDiffAt ℝ ∞ X 0) (i : Fin d) (w : H) (j : ℕ) :
    iteratedDeriv j (fun t ↦ X t i w) 0 = iteratedDeriv j X 0 i w :=
  linear_jet ((ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.proj i : Rows H d →L[ℝ] H →L[ℝ] ℝ)) s j

theorem uniform_case (prepare : ScalarPreparation) (hyp : SmoothImageFactors d r)
    (block : BlockStep d (width r + 1)) : UniformCase (d+1) (r+1) (1 + width r) := by
  intro m D c p
  by_contra! fail
  obtain ⟨e, pe, detect⟩ := detector (d+1) p
  have select (l : ℕ) : ∃ g : ℝ → ℝ, Bound (box 1) l g 1 ∧
      (∃ j ≤ D, 2*e ≤ ‖iteratedDeriv j g 0‖) ∧ BadEntry (d+1) (r+1) (1 + width r) m l g := by
    obtain ⟨H, normed, hilbert, complete, X, b, rk, ⟨j, hj, big⟩, bad⟩ :=
      fail l (radius l) (radius_mem l) l (Nat.cast_nonneg _)
    obtain ⟨i, w, hw, det⟩ := detect H _ big
    refine ⟨fun x ↦ X x i w, (b.coord i).eval hw, ⟨j, hj, ?_⟩,
      H, normed, hilbert, complete, X, i, w, hw, rfl, b, rk, bad⟩
    rw [entry_jet (b.smooth _ (by norm_num [box]))]
    exact det
  choose g b big bad using select
  obtain ⟨k, _, a, ha, boxData⟩ := prepare D (2*e) (by positivity) g b big
  obtain ⟨s, solve⟩ := prepared_case hyp block k m ha
  obtain ⟨B, pb, late⟩ := boxData s
  obtain ⟨K, _, applyStep⟩ := solve B pb
  obtain ⟨N, hN⟩ := exists_nat_ge (max K a⁻¹)
  obtain ⟨l, hl, h, u, v, prepared⟩ := late (max N s)
  obtain ⟨H, _, _, _, X, i, w, hw, hg, bx, rk, no⟩ := bad l
  rw [hg] at prepared
  have yes := applyStep H X i w h u v hw (bx.lower (by omega)) rk prepared
  have bounds : max K a⁻¹ ≤ (l:ℝ) :=
    hN.trans (by exact_mod_cast (show N ≤ l by omega))
  have sub : radius l ≤ a :=
    (inv_le_comm₀ (by positivity : 0 < (l:ℝ)+2) ha.1).mpr
      ((max_le_iff.mp bounds).2.trans (by linarith))
  exact no (yes.restrict sub (max_le_iff.mp bounds).1)

theorem UniformCase.measured (step : UniformCase d r n) : FiniteType d r n := by
  intro m _ D c p
  obtain ⟨s, a, ha, K, pk, run⟩ := step m D c p
  refine ⟨s, a, ha, Assembly.conversion d n * K, ?_, ?_⟩
  · unfold Assembly.conversion
    positivity
  intro H _ _ _ X sm rk b det
  exact (run H X (unit_bound sm b) rk det).measured

theorem local_induction (prepare : ScalarPreparation)
    (blocks : ∀ d r, r ≤ d → BlockStep d (width r + 1)) : FiniteTypeStep :=
  fun d r le hyp ↦ (uniform_case prepare hyp (blocks d r le)).measured

end Submersion.Interval.Local
