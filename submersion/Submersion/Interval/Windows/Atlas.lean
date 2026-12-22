module

public import Submersion.Interval.Windows.Normalize

/-!
# The uniformly controlled charts wherever the finite jet is nonzero

The chosen radii have Lipschitz constant at most 1/32. A factor chart
extends to sixteen times its radius. The extra room will let one
chart supply a whole complementary interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Local

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j M : ℕ} {K R S A x : ℝ} {f : ℝ → V}

theorem Control.adjust (h : Control j M K R f x) (p : 0 ≤ K) (r : 0 ≤ R)
    (s : 0 ≤ S) (a : 1 ≤ A) (le : R ≤ A*S) : Control j M (K*A^M) S f x := by
  intro i hi
  refine (h i hi).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r le _) p).trans ?_)
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a (Nat.sub_le _ _)) p) (pow_nonneg s _)

theorem Control.weaken (h : Control j M K R f x) (r : 0 ≤ R) (le : K ≤ A) :
    Control j M A R f x :=
  fun i hi ↦ (h i hi).trans (mul_le_mul_of_nonneg_right le (pow_nonneg r _))

def active (σ : ℝ → ℝ) := {x | x ∈ large ∧ 0 < σ x}

structure Gauge (σ : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ large, 0 ≤ σ x
  small : ∀ x ∈ large, σ x ≤ 1
  lip : ∀ x ∈ large, ∀ y ∈ large, 32*(σ y - σ x) ≤ dist x y

variable {H : Type} [NormedAddCommGroup H] {d r n : ℕ} {δ : ℝ}

section

variable [NormedSpace ℝ H] {X : ℝ → Rows H d} {ρ : ℝ → ℝ}

def Atlas (X : ℝ → Rows H d) (j M n : ℕ) (K : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ x ∈ active σ, ∃ F : ℝ → Pair H d n, ∀ y, dist y x < 16*σ x →
    Good X F y ∧ Control j M K (σ x) F y

theorem gauge (scale : Scale X (M*2) ρ) (p : δ ∈ Ioo (0:ℝ) 1) :
    Gauge (fun x ↦ δ/256*ρ x) := by
  have low := p.1
  constructor
  · intro x hx
    have l := (scale.range x (large_sub hx)).1
    positivity
  · intro x hx
    exact (mul_le_of_le_one_right (by positivity) (scale.range x (large_sub hx)).2).trans
      (by linarith [p.2])
  · intro x hx y hy
    have e := scale.lip x (large_sub hx) y (large_sub hy)
    have t := mul_le_mul_of_nonneg_left (show ρ y - ρ x ≤ dist x y by linarith) low.le
    nlinarith only [t, mul_le_mul_of_nonneg_right p.2.le (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := x) (y := y)]

theorem physical_jet (p : 0 < R) (k : 0 ≤ K) (d M : ℕ) {i : ℕ} (l : i ≤ M) :
    √(mass d (M*2) R) * ((R/8)⁻¹)^i * K ≤
      (√(cap d (M*2)) * 8^M * K) * R^(M-i) := by
  have c := cap_pos d (M*2)
  rw [mass, Real.sqrt_mul c.le, pow_mul, Real.sqrt_sq (pow_nonneg p.le _),
    inv_div, div_pow, pow_sub₀ R p.ne' l]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) l
  calc
    _ ≤ √(cap d (M*2)) * R^M * (8^M/R^i) * K := by gcongr
    _ = _ := by ring

end

/-- The finite order, chart bound and radius rules are fixed before H and X. -/
theorem atlas_exists (ft : FiniteType d r n) (j M : ℕ) (pm : 1 ≤ M) (le : j ≤ M) :
    ∃ s : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), ContDiffOn ℝ ∞ X inputDomain →
      (∀ t ∈ inputDomain, rowRank (X t) ≤ r) → JetBound hsNorm X core s 1 →
      ∃ σ, Gauge σ ∧ Atlas X j M n A σ ∧
        ∀ x ∈ large, σ x = 0 ↔ ∀ i < M*2, iteratedDeriv i X x = 0 := by
  have c := cap_pos d (M*2)
  obtain ⟨s, δ, hδ, K, k, solve⟩ := ft M pm (M*2) (8^(M*2)*cap d (M*2))⁻¹ (by positivity)
  have dp := hδ.1
  let B := √(cap d (M*2)) * 8^M * K
  have bp : 0 ≤ B := by unfold B; positivity
  refine ⟨max s (M*2), B*(256/δ)^M, by positivity, ?_⟩
  intro H _ _ _ X sm rank unit
  obtain ⟨ρ, sc⟩ := scale_exists (by omega : 0 < M*2) sm (norm_bound unit (le_max_right _ _))
  let σ (x) := δ/256*ρ x
  refine ⟨σ, gauge sc hδ, ?_, ?_⟩
  · intro x hx
    have hx' := hx.1
    have z : 0 < δ/256 * ρ x := hx.2
    have p : 0 < ρ x := pos_of_mul_pos_right z (by positivity)
    let A := mass d (M*2) (ρ x)
    let R := ρ x/8
    have a : 0 < A := mass_pos _ _ p
    have pr : 0 < R := by unfold R; positivity
    have maps : MapsTo (fun t ↦ x + R*t) (box 1) inputDomain :=
      fun t ht ↦ core_sub (window sc hx' ht).1
    have s₀ : ContDiffOn ℝ ∞ (zoom x R A X) (box 1) :=
      (sm.comp (by fun_prop) maps).const_smul _
    have u : JetBound hsNorm X core s 1 :=
      ⟨zero_le_one, fun t ht i hi ↦ unit.2 _ ht _ (hi.trans (le_max_left _ _))⟩
    obtain ⟨C, L, fr, c', l', bc, bl, sum⟩ := solve H _ s₀
      (fun t ht ↦ (rank_scale _ _).trans (rank _ (maps ht)))
      (normalized sc hx' p sm u) (detected sc hx' p sm)
    obtain ⟨F, hf⟩ := restore_chart a pr fr bc bl sum
    refine ⟨F, ?_⟩
    intro y hy
    have inc : 16*σ x ≤ δ*R := by unfold σ R; nlinarith
    obtain ⟨good, bound⟩ := hf y (hy.trans_le inc)
    have g : Control j M B (ρ x) F y :=
      fun i hi ↦ (bound _ (hi.trans le)).trans (physical_jet p k d M (hi.trans le))
    have mult : 1 ≤ 256/δ := (le_div_iff₀ dp).mpr (by linarith [hδ.2])
    exact ⟨good, g.adjust bp p.le z.le mult (le_of_eq (by unfold σ; field_simp))⟩
  · intro x hx
    rw [← sc.zero_iff (large_sub hx)]
    simp [σ, dp.ne']

end Submersion.Interval.Windows
