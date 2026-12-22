module

public import Submersion.Interval.Assembly.Upgrade

/-!
# Unit input bounds and the rank induction

Normalize at the least admissible input bound on the fixed compact box.
This keeps the chosen witnesses independent of any larger bound supplied
when applying the theorem.
-/

@[expose] public section

noncomputable section

open Set Module
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

/-- The normalized finite-order assertion used in the rank step. -/
def UnitOrders (d r n : ℕ) : Prop :=
  ∀ j : ℕ, ∃ s : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), ContDiffOn ℝ ∞ X inputDomain →
      (∀ t ∈ inputDomain, rowRank (X t) ≤ r) →
      JetBound hsNorm X (Icc (-7/4) (7/4)) s 1 →
      ∃ F : ℝ → Pair H d n, Member X j F ∧ JetBound norm F middle j K

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {d r n j : ℕ}
  {X : ℝ → Rows H d}

private theorem compact_sub : Icc (-7/4) (7/4) ⊆ inputDomain :=
  Icc_subset_Ioo (by norm_num : (-2:ℝ) < -7/4) (by norm_num : (7:ℝ)/4 < 2)

private theorem large_sub : large ⊆ Icc (-7/4) (7/4) :=
  Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (by norm_num : (-7:ℝ)/4 ≤ -3/2) (by norm_num : (3:ℝ)/2 ≤ 7/4))

theorem least_bound (sx : ContDiffOn ℝ ∞ X inputDomain) (s : ℕ) :
    ∃ B, JetBound hsNorm X (Icc (-7/4) (7/4)) s B ∧
      ∀ b, JetBound hsNorm X (Icc (-7/4) (7/4)) s b → B ≤ b := by
  let U := {b | JetBound hsNorm X (Icc (-7/4) (7/4)) s b}
  have ne : U.Nonempty := by
    have bound (k) : ∃ C : ℝ, ∀ x ∈ Icc (-7/4) (7/4), ‖iteratedDeriv k X x‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn
        ((smooth_jet isOpen_Ioo sx k).continuousOn.mono compact_sub)
    choose C c using bound
    let A := ∑ k ∈ Finset.range (s+1), |C k|
    have p : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨√(d:ℝ)*A, by positivity, fun x hx k hk ↦ hs_bound p ?_⟩
    exact (c k x hx).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.mpr hk)))
  refine ⟨sInf U, ⟨Real.sInf_nonneg (fun b hb ↦ hb.1), ?_⟩,
    fun _ h ↦ csInf_le (show BddBelow U from ⟨0, fun _ hb ↦ hb.1⟩) h⟩
  exact fun x hx k hk ↦ le_csInf ne fun _ hb ↦ hb.2 x hx k hk

theorem hs_scale (c : ℝ) (Y : Rows H d) : hsNorm (c • Y) = ‖c‖ * hsNorm Y := by
  unfold hsNorm
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem hs_zero {Y : Rows H d} (h : hsNorm Y ≤ 0) : Y = 0 := by
  have e : ∑ i, ‖Y i‖ ^ 2 = 0 := by
    have z : hsNorm Y = 0 := le_antisymm h (Real.sqrt_nonneg _)
    exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp z
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp e i (Finset.mem_univ _)))

theorem rank_scale (c : ℝ) (Y : Rows H d) : rowRank (c • Y) ≤ rowRank Y := by
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  refine ⟨c • v, ?_⟩
  funext i
  exact map_smul (Y i) c v

theorem Member.restore {F : ℝ → Pair H d n} {a : ℝ} (p : 0 < a)
    (sx : ContDiffOn ℝ ∞ X inputDomain) (h : Member (a⁻¹ • X) j F) :
    Member X j (√a • F) := by
  have flat (t) (ht : t ∈ large) : FlatAt (a⁻¹ • X) t ↔ FlatAt X t := by
    have s := sx.contDiffAt (isOpen_Ioo.mem_nhds (compact_sub (large_sub ht)))
    unfold FlatAt
    apply forall_congr'
    intro k
    rw [iteratedDeriv_const_smul (s.of_le (by simp)), smul_eq_zero]
    simp [p.ne']
  refine ⟨h.finite.const_smul (√a), ?_, ?_, ?_⟩
  · intro t ht no
    exact (h.smooth t ht (mt (flat t ht).mp no)).const_smul (√a)
  · intro t ht z k hk
    have s : ContDiffAt ℝ k F t :=
      (h.finite.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_const_smul s, h.vanish t ht ((flat t ht).mpr z) k hk, smul_zero]
  · intro t ht
    obtain ⟨pro, im⟩ := h.valid t ht
    constructor
    · intro v i
      rw [Pi.smul_apply, apply_scaled, ← pro, Real.sq_sqrt p.le]
      change X t i v = a * (a⁻¹ * X t i v)
      rw [mul_inv_cancel_left₀ p.ne']
    · intro l
      obtain ⟨v, hv⟩ := im l
      refine ⟨√a • a⁻¹ • v, fun i ↦ ?_⟩
      change √a • (F t).1 i l = _
      rw [hv, map_smul, map_smul]
      rfl

theorem UnitOrders.restore (unit : UnitOrders d r n) : FiniteOrders d r n := by
  intro j
  obtain ⟨s, K, p, use⟩ := unit j
  refine ⟨s, K, p, ?_⟩
  intro H _ _ _ X sx rank
  obtain ⟨a, ha, least⟩ := least_bound sx s
  rcases ha.1.eq_or_lt with z | pos
  · refine ⟨fun _ ↦ 0, ⟨contDiffOn_const, fun _ _ _ ↦ contDiffAt_const, ?_, ?_⟩, ?_⟩
    · intro t _ _ k _
      simp
    · intro t ht
      have e := ha.2 t (large_sub ht) 0 (Nat.zero_le _)
      rw [iteratedDeriv_zero, ← z] at e
      rw [hs_zero e]
      exact represents_zero
    · exact fun _ _ ↦ ⟨by positivity, fun _ _ _ _ ↦ by simp; positivity⟩
  have one : JetBound hsNorm (a⁻¹ • X) (Icc (-7/4) (7/4)) s 1 := by
    refine ⟨zero_le_one, fun t ht k hk ↦ ?_⟩
    have c := sx.contDiffAt (isOpen_Ioo.mem_nhds (compact_sub ht))
    rw [iteratedDeriv_const_smul (c.of_le (by simp)), hs_scale,
      Real.norm_of_nonneg (inv_pos.mpr pos).le]
    exact (mul_le_mul_of_nonneg_left (ha.2 t ht k hk) (inv_pos.mpr pos).le).trans_eq
      (inv_mul_cancel₀ pos.ne')
  obtain ⟨F, h, bd⟩ := use H (a⁻¹ • X) (sx.const_smul a⁻¹) (fun t ht ↦
    (rank_scale _ _).trans (rank t ht)) one
  refine ⟨_, h.restore pos sx, ?_⟩
  intro B hb
  refine ⟨by positivity, ?_⟩
  intro x hx k hk
  have c := h.finite.contDiffAt (isOpen_Ioo.mem_nhds (middle_sub hx))
  rw [iteratedDeriv_const_smul (c.of_le (by exact_mod_cast hk)), norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul (bd.2 x hx k hk) (Real.sqrt_le_sqrt (least B hb))
    (Real.sqrt_nonneg _) p

end Submersion.Interval.Assembly
