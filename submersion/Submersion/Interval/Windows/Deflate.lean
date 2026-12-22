module

public import Submersion.Interval.Windows.Ordinary
public import Submersion.Interval.Local.Rank

/-!
# The first nonzero derivative at a high-order zero

Repeated division preserves the rank bound by closedness. A single
nonvanishing residual curve gives a neighborhood with no other zeros.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Local Factorization

variable {d r n k : ℕ} {z : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : ℝ → Rows H d}

omit [CompleteSpace H] in
theorem interior_bound (sm : ContDiffOn ℝ ∞ X inputDomain) (k : ℕ) :
    ∃ K, Bound (box (7/4)) k X K := by
  obtain ⟨K, b, _⟩ := least_bound sm k
  have sub : box (7/4) ⊆ core := by
    rw [box, core, neg_div]
    exact Ioo_subset_Icc_self
  exact ⟨K, fun _ ht ↦ sm.contDiffAt (isOpen_Ioo.mem_nhds (core_sub (sub ht))),
    b.1, fun x hx i l ↦ (norm_le_hs _).trans (b.2 x (sub hx) i l)⟩

theorem deflate (sm : ContDiffOn ℝ ∞ X inputDomain)
    (rank : ∀ t ∈ inputDomain, rowRank (X t) ≤ r) (hz : z ∈ large)
    (zero : ∀ i < k, iteratedDeriv i X z = 0) (nz : iteratedDeriv k X z ≠ 0) :
    ∃ Y : ℝ → Rows H d, ContDiffOn ℝ ∞ Y inputDomain ∧
      (∀ t ∈ inputDomain, rowRank (Y t) ≤ r) ∧ Y z ≠ 0 ∧
      ∀ t ∈ inputDomain, X t = (t-z)^k • Y t := by
  induction k generalizing X with
  | zero => exact ⟨X, sm, rank, by simpa using nz, by simp⟩
  | succ k ih =>
    have mem : z ∈ box 2 := core_sub (large_sub hz)
    have center : z ∈ box (7/4) := by
      change -3/2 < z ∧ z < 3/2 at hz
      constructor <;> linarith
    have val : X z = 0 := by simpa using zero 0 (by omega)
    have s : ContDiffOn ℝ ∞ (divided z X) inputDomain := divided_smooth sm mem
    have h := divided_rank (a := 2) sm mem val rank
    obtain ⟨K, b⟩ := interior_bound sm (k+1)
    have low (i) (hi : i < k) : iteratedDeriv i (divided z X) z = 0 := by
      rw [divided_at b center i (by omega), zero _ (by omega), smul_zero]
    have high : iteratedDeriv k (divided z X) z ≠ 0 := by
      rw [divided_at b center k le_rfl]
      exact smul_ne_zero (by positivity) nz
    obtain ⟨Y, sy, ry, y, eq⟩ := ih s h low high
    refine ⟨Y, sy, ry, y, fun t ht ↦ ?_⟩
    have e := sub_eq_smul (a := 2) sm mem ht
    rw [val, sub_zero, eq _ ht, smul_smul, ← pow_succ'] at e
    exact e

omit [CompleteSpace H] in
theorem unit_scale (sm : ContDiffOn ℝ ∞ X inputDomain) (s : ℕ) :
    ∃ a : ℝ, 0 < a ∧ JetBound hsNorm (a⁻¹ • X) core s 1 := by
  obtain ⟨K, b, _⟩ := least_bound sm s
  have p : 0 < K+1 := by linarith [b.1]
  refine ⟨K+1, p, zero_le_one, ?_⟩
  intro t ht i l
  have reg := sm.contDiffAt (isOpen_Ioo.mem_nhds (core_sub ht))
  rw [iteratedDeriv_const_smul (reg.of_le (by simp)), hs_scale, Real.norm_of_nonneg
    (inv_pos.mpr p).le, inv_mul_le_iff₀ p, mul_one]
  exact (b.2 t ht i l).trans (le_add_of_nonneg_right zero_le_one)

omit [CompleteSpace H] in
theorem rescale_good {F : ℝ → Pair H d n} {a : ℝ} (p : 0 < a)
    (h : Good (a⁻¹ • X) F z) : Good X (√a • F) z := by
  refine ⟨h.smooth.const_smul (√a), ?_, ?_⟩
  · intro w i
    rw [Pi.smul_apply, apply_scaled, ← h.rep.product, Real.sq_sqrt p.le]
    exact (mul_inv_cancel_left₀ p.ne' _).symm
  · intro i
    obtain ⟨w, hw⟩ := h.rep.image i
    refine ⟨√a • a⁻¹ • w, fun j ↦ ?_⟩
    change √a • (F z).1 j i = _
    rw [hw, map_smul, map_smul]
    rfl

theorem nonzero_chart (ft : FiniteType d r n) (sm : ContDiffOn ℝ ∞ X inputDomain)
    (rank : ∀ t ∈ inputDomain, rowRank (X t) ≤ r) (hz : z ∈ large) (nz : X z ≠ 0) :
    ∃ F : ℝ → Pair H d n, ∀ᶠ t in 𝓝 z, Good X F t := by
  obtain ⟨s, A, _, build⟩ := atlas_exists ft 0 1 le_rfl (by decide)
  obtain ⟨a, p, b⟩ := unit_scale sm s
  obtain ⟨σ, g, localData, e⟩ := build H (a⁻¹ • X) (sm.const_smul a⁻¹)
    (fun t ht ↦ (rank_scale _ _).trans (rank t ht)) b
  have l : 0 < σ z := by
    refine lt_of_le_of_ne (g.nonneg z hz) (fun h ↦ ?_)
    have q := (e z hz).mp h.symm 0 (by decide)
    rw [iteratedDeriv_zero, Pi.smul_apply] at q
    exact smul_ne_zero (inv_ne_zero p.ne') nz q
  obtain ⟨F, fr⟩ := localData z ⟨hz, l⟩
  refine ⟨√a • F, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z (show 0 < 16*σ z by positivity)] with t ht
  exact rescale_good p (fr t ht).1

end Submersion.Interval.Windows
