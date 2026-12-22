module

public import Submersion.Division.Distance.Scales

/-!
# Uniform comparison and all derivative estimates

The value controls the distance on both sides. In positive
orders the constant summand disappears, and the derivative
of order k costs at most a constant times d to the power 1−k.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Division.Distance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (D : Cutoffs C)

theorem lower (x : E) : infDist x C ≤ delta D x := by
  rcases infDist_nonneg (x := x) (s := C) |>.eq_or_lt with h | p
  · simp [delta, ← h]
  let n := index (infDist x C)
  rw [(formula D (fits p)).eq_of_nhds, piece, smul_eq_mul]
  exact (fits p).2.le.trans (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (by norm_num) (positive n).le) (D.nonneg _ (positive n) x)))

theorem upper : ∃ B : ℝ, 0 < B ∧ ∀ x, delta D x ≤ B * infDist x C := by
  obtain ⟨A, ha, e⟩ := D.bound 0
  refine ⟨12 * (7*A+1), by positivity, fun x ↦ ?_⟩
  rcases infDist_nonneg (x := x) (s := C) |>.eq_or_lt with h | p
  · simp [delta, ← h]
  let n := index (infDist x C)
  have b := e _ (positive n) x
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (D.nonneg _ (positive n) x),
    pow_zero, one_mul] at b
  have le : length n ≤ 12 * infDist x C := by linarith [(fits p).1]
  rw [(formula D (fits p)).eq_of_nhds, piece, smul_eq_mul]
  calc
    _ ≤ 7 * length n * A + length n := by
      have := positive n
      gcongr
    _ = length n * (7*A+1) := by ring
    _ ≤ 12 * infDist x C * (7*A+1) := mul_le_mul_of_nonneg_right le (by positivity)
    _ = _ := by ring

theorem smooth (hc : IsClosed C) (ne : C.Nonempty) : ContDiffOn ℝ ∞ (delta D) Cᶜ := by
  intro x hx
  have p := (hc.notMem_iff_infDist_pos ne).mp hx
  exact ((smooth_piece D _).contDiffAt.congr_of_eventuallyEq
    (formula D (fits p))).contDiffWithinAt

theorem piece_bound {k : ℕ} (hk : 1 ≤ k) {A : ℝ}
    (b : ∀ t > 0, ∀ x, ‖iteratedFDeriv ℝ k (D.f t) x‖ ≤ t⁻¹ ^ k * A)
    (n : ℤ) (x : E) :
    ‖iteratedFDeriv ℝ k (piece D n) x‖ ≤ 7 * length n * ((length n)⁻¹ ^ k * A) := by
  have p := positive n
  unfold piece
  rw [iteratedFDeriv_add_const_apply hk,
    iteratedFDeriv_const_smul_apply' ((D.smooth _ p).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 7 * length n)]
  exact mul_le_mul_of_nonneg_left (b _ p x) (by positivity)

theorem scale_bound {t d A : ℝ} (p : 0 < d) (a : 0 ≤ A) (le : d ≤ t) (lt : t / 12 < d)
    (k : ℕ) : 7 * t * (t⁻¹ ^ k * A) ≤ (84*A+1) * d ^ (1 - (k:ℤ)) := by
  have pt := p.trans_le le
  rw [zpow_sub₀ p.ne', zpow_one, zpow_natCast, div_eq_mul_inv, ← inv_pow]
  have b := pow_le_pow_left₀ (inv_nonneg.mpr pt.le) (inv_anti₀ p le) k
  have bt : t ≤ 12*d := by linarith
  calc
    _ ≤ 7 * (12*d) * (d⁻¹ ^ k * A) := by gcongr
    _ = (84*A) * (d * d⁻¹ ^ k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem estimates (hc : IsClosed C) (ne : C.Nonempty) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∉ C,
      ‖iteratedFDeriv ℝ k (delta D) x‖ ≤ B * (infDist x C) ^ (1 - (k:ℤ)) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · obtain ⟨B, p, b⟩ := upper D
    refine ⟨B, p, fun x _ ↦ ?_⟩
    simpa only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (infDist_nonneg.trans (lower D x)),
      Nat.cast_zero, sub_zero, zpow_one] using b x
  obtain ⟨A, a, b⟩ := D.bound k
  refine ⟨84*A+1, by positivity, fun x hx ↦ ?_⟩
  have p := (hc.notMem_iff_infDist_pos ne).mp hx
  rw [((formula D (fits p)).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (piece_bound D hk b _ x).trans (scale_bound p a (fits p).2.le (fits p).1 k)

/-- The regularized distance lemma in the full Fréchet norm. -/
theorem regularized_distance [FiniteDimensional ℝ E] (hc : IsClosed C) (ne : C.Nonempty) :
    ∃ (δ : E → ℝ) (B : ℝ), 0 < B ∧ ContDiffOn ℝ ∞ δ Cᶜ ∧ (∀ x ∉ C, 0 < δ x) ∧
      (∀ x, infDist x C ≤ δ x ∧ δ x ≤ B * infDist x C) ∧
      ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ x ∉ C,
        ‖iteratedFDeriv ℝ k δ x‖ ≤ A * (infDist x C) ^ (1 - (k:ℤ)) := by
  let U := cutoffs C
  obtain ⟨B, p, b⟩ := upper U
  exact ⟨delta U, B, p, smooth U hc ne, fun x hx ↦
    ((hc.notMem_iff_infDist_pos ne).mp hx).trans_le (lower U x),
    fun x ↦ ⟨lower U x, b x⟩, estimates U hc ne⟩

end Submersion.Division.Distance
