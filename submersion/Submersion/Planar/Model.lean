module

public import Submersion.Planar.Layers
public import Submersion.Planar.Series
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# One smooth row and one joint relation

On the test set of order k the row is proportional to (t^k, δₖ(z)), with the
second entry taken with a minus sign in the relation. Weighting the two entries
together leaves this ratio intact. The very same open sets, now in the fiber,
select individual test columns arbitrarily close to the origin.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Planar

/-- The two local identities needed for the frame obstruction. The row equation holds globally. -/
structure Model extends Layers where
  row : Plane → Plane
  col : Space → Plane
  smooth_row : ContDiff ℝ ∞ row
  smooth_col : ContDiff ℝ ∞ col
  relation : ∀ x, (row x.1).1 * (col x).1 = (row x.1).2 * (col x).2
  δ : ℕ → ℝ → ℝ
  δ_ne : ∀ k z, z ∈ test k → δ k z ≠ 0
  force : ∀ᶠ x in 𝓝 (0 : Plane), ∀ k, x.2 ∈ test k → ∀ u v : ℝ,
    (row x).1 * u = (row x).2 * v → x.1 ^ k * u = δ k x.2 * v
  coeff : ℕ → ℝ → ℝ → ℝ
  coeff_ne : ∀ k y z, y ∈ test k → z ∈ stratum k → coeff k y z ≠ 0
  sample : ∀ᶠ x in 𝓝 (0 : Space), ∀ q, x.2 ∈ test q →
    (col x).2 = x.1.1 ^ q * coeff q x.2 x.1.2

private theorem supports (s : ℕ → Set ℝ) (hs : ∀ k, IsOpen (s k)) :
    ∃ d : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (d k)) ∧ ∀ k z, d k z ≠ 0 ↔ z ∈ s k := by
  choose d hd smooth _ using fun k ↦ (hs k).exists_contDiff_support_eq (n := ⊤)
  exact ⟨d, smooth, fun k z ↦ by rw [← hd k]; rfl⟩

private def rowPart (d : ℕ → ℝ → ℝ) (k : ℕ) (p : Plane) : Plane :=
  (d k p.2 * p.1 ^ k, d k p.2 * d k p.2)

private def colPart (d g : ℕ → ℝ → ℝ) (q : ℕ) (x : Space) : Plane :=
  let (t, z) := x.1
  (d q x.2 * g q z * (∑ k ∈ Finset.range (q + 1), t ^ (q - k) * d k z),
    d q x.2 * g q z * t ^ q)

private theorem zero_col {d g : ℕ → ℝ → ℝ} {x : Space} {q : ℕ}
    (h : d q x.2 = 0) : colPart d g q x = 0 := by
  simp [colPart, h]

private theorem syzygy (L : Layers) {d g : ℕ → ℝ → ℝ}
    (hd : ∀ k z, d k z ≠ 0 ↔ z ∈ L.test k)
    (hg : ∀ k z, g k z ≠ 0 ↔ z ∈ L.good k)
    (k q : ℕ) (x : Space) (hk : x.1.2 ∈ L.test k) :
    (rowPart d k x.1).1 * (colPart d g q x).1 =
      (rowPart d k x.1).2 * (colPart d g q x).2 := by
  by_cases h : g q x.1.2 = 0
  · simp [colPart, h]
  have le : k ≤ q := le_of_not_gt fun l ↦ L.avoid l ((hg _ _).mp h) hk
  have hsum : (∑ i ∈ Finset.range (q + 1), x.1.1 ^ (q - i) * d i x.1.2) =
      x.1.1 ^ (q - k) * d k x.1.2 := by
    apply Finset.sum_eq_single_of_mem k (Finset.mem_range_succ_iff.mpr le)
    intro i _ hi
    have : d i x.1.2 = 0 := by
      by_contra hn
      exact hi (L.unique ((hd _ _).mp hn) hk)
    rw [this, mul_zero]
  have hp : x.1.1 ^ k * x.1.1 ^ (q - k) = x.1.1 ^ q := by
    rw [← pow_add, Nat.add_sub_of_le le]
  simp only [rowPart, colPart, hsum]
  linear_combination d k x.1.2 ^ 2 * d q x.2 * g q x.1.2 * hp

theorem model_exists : Nonempty Model := by
  obtain ⟨L⟩ := layers_exist
  obtain ⟨d, sd, hd⟩ := supports L.test L.test_open
  obtain ⟨g, sg, hg⟩ := supports L.good L.good_open
  have sr (k : ℕ) : ContDiff ℝ ∞ (rowPart d k) := by
    unfold rowPart
    fun_prop
  have sc (q : ℕ) : ContDiff ℝ ∞ (colPart d g q) := by
    unfold colPart
    fun_prop
  obtain ⟨a, r, χ, ha, hr, hχ, row⟩ := assemble _ sr
  obtain ⟨b, s, ψ, hb, hs, hψ, col⟩ := assemble _ sc
  have row_at (p : Plane) (k : ℕ) (hk : p.2 ∈ L.test k) :
      a p = r k • χ p • rowPart d k p := by
    apply row
    intro i hi
    have : d i p.2 = 0 := by
      by_contra hn
      exact hi (L.unique ((hd i _).mp hn) hk)
    simp [rowPart, this]
  have col_at (x : Space) (q : ℕ) (hq : x.2 ∈ L.test q) :
      b x = s q • ψ x • colPart d g q x := by
    apply col
    intro i hi
    apply zero_col
    by_contra hn
    exact hi (L.unique ((hd i _).mp hn) hq)
  refine ⟨⟨L, a, b, ha, hb, ?_, d, fun k z ↦ (hd k z).mpr, ?_,
    fun q y z ↦ s q * (d q y * g q z), ?_, ?_⟩⟩
  · intro x
    by_cases hy : ∃ q, x.2 ∈ L.test q
    · obtain ⟨q, hq⟩ := hy
      rw [col_at x q hq]
      by_cases hz : ∃ k, x.1.2 ∈ L.test k
      · obtain ⟨k, hk⟩ := hz
        rw [row_at x.1 k hk]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination r k * χ x.1 * s q * ψ x * syzygy L hd hg k q x hk
      · have h (i : ℕ) : d i x.1.2 = 0 := by
          by_contra hn
          exact hz ⟨i, (hd i _).mp hn⟩
        rw [row x.1 0 (fun i _ ↦ by simp [rowPart, h])]
        simp [rowPart, h]
    · have h (i : ℕ) : d i x.2 = 0 := by
        by_contra hn
        exact hy ⟨i, (hd i _).mp hn⟩
      rw [col x 0 (fun i _ ↦ zero_col (h i))]
      simp [colPart, h]
  · filter_upwards [hχ] with p hp
    intro k hk u v eq
    rw [row_at p k hk, hp, one_smul] at eq
    apply mul_left_cancel₀ (mul_ne_zero (hr k).ne' ((hd k _).mpr hk))
    simpa only [rowPart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc] using eq
  · intro k y z hy hz
    exact mul_ne_zero (hs k).ne' (mul_ne_zero ((hd k _).mpr hy) ((hg k _).mpr (L.positive k hz)))
  · filter_upwards [hψ] with x hx
    intro q hq
    rw [col_at x q hq, hx, one_smul]
    simp only [Prod.smul_snd, smul_eq_mul, colPart]
    ring

end Submersion.Planar
