module

public import Submersion.Interval.Local.Remainders
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The finite-dimensional subspace seen by the polynomial rows

Each coefficient contributes at most p Riesz vectors. Compatibility
makes the same subspace suffice for the lower block at every root.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

open Module
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {p d k m : ℕ} {a B : ℝ}

def Sees (S : Submodule ℝ H) (Y : Rows H p) : Prop :=
  ∀ x y : H, (∀ u ∈ S, ⟪u, x⟫_ℝ = ⟪u, y⟫_ℝ) → atVector Y x = atVector Y y

theorem Sees.project {S : Submodule ℝ H} [FiniteDimensional ℝ S]
    {Y : Rows H p} (h : Sees S Y) (x : H) :
    atVector Y (S.orthogonalProjectionOnto x) = atVector Y x :=
  h _ _ fun u hu ↦ S.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, hu⟩ x

theorem Sees.mono {S T : Submodule ℝ H} {Y : Rows H p}
    (h : Sees S Y) (le : S ≤ T) : Sees T Y :=
  fun x y e ↦ h x y (fun u hu ↦ e u (le hu))

theorem constant_support [CompleteSpace H] (A : Rows H p) :
    ∃ S : Submodule ℝ H, FiniteDimensional ℝ S ∧ finrank ℝ S ≤ p ∧ Sees S A := by
  let u (i) := (InnerProductSpace.toDual ℝ H).symm (A i)
  let S := Submodule.span ℝ (Set.range u)
  refine ⟨S, FiniteDimensional.span_of_finite ℝ (Set.finite_range _), ?_, ?_⟩
  · simpa only [Set.finrank, S, Fintype.card_fin] using finrank_range_le_card (R := ℝ) u
  · intro x y h
    funext i
    have e := h (u i) (Submodule.subset_span (mem_range_self i))
    simpa only [u, atVector, InnerProductSpace.toDual_symm_apply] using e

theorem polynomial_support [CompleteSpace H] {Y : ℝ → Rows H p} (y : Below k Y) :
    ∃ S : Submodule ℝ H, FiniteDimensional ℝ S ∧ finrank ℝ S ≤ k*p ∧
      ∀ t, Sees S (Y t) := by
  induction y with
  | zero =>
    exact ⟨⊥, inferInstance, by simp, fun _ _ _ _ ↦ rfl⟩
  | @succ k Y c _ ih =>
    obtain ⟨T, ft, dt, ht⟩ := constant_support c
    obtain ⟨S, fs, ds, hs⟩ := ih
    refine ⟨S ⊔ T, inferInstance, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have h := Submodule.finrank_sup_add_finrank_inf_eq S T
      omega
    · intro t x y e
      have l := (hs t).mono (le_sup_left (b := T)) x y e
      have r := ht.mono (le_sup_right (a := S)) x y e
      rw [at_add, at_add, at_smul, at_smul, l, r]

theorem lower_support {h : ℝ → ℝ} {Z : ℝ → Mat d p}
    {Y : ℝ → Rows H p} {W : ℝ → Rows H d}
    (s : Split a k h) (b : Bound (box (2*a)) m W B)
    (com : ∀ t ∈ box (2*a), Compatible (h t) (Z t) (Y t) (W t))
    {S : Submodule ℝ H} (hy : ∀ t, Sees S (Y t))
    (x : ℝ) (hx : x ∈ box (2*a)) : Sees S (W x) := by
  intro u v e
  funext i
  have c (w : H) : Tendsto (fun t ↦ W t i w) (𝓝[≠] x) (𝓝 (W x i w)) :=
    (((b.coord i).smooth x hx).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  apply tendsto_nhds_unique_of_eventuallyEq (c u) (c v)
  filter_upwards [s.near x,
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.eventually_mem hx)] with t nz ht
  apply mul_left_cancel₀ nz
  rw [com t ht u i, com t ht v i]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (Z t i j * ·) (congrFun (hy t u v e) j)

end Submersion.Interval.Local.Rational
