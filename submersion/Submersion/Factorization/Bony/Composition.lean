module

public import Submersion.Interval.Windows.Charts
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform composition at a moving scale

The outside function only needs to be smooth at points of a fixed
compact set. All estimates are pointwise, including when the inside
function changes from one interval to another.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Local Interval.Windows

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {D A B x : ℝ} {n : ℕ}
  {u : ℝ → V} {v : ℝ → W} {φ : V → W} {K : Set V}

def Scaled (n : ℕ) (D A : ℝ) (u : ℝ → V) (x : ℝ) : Prop :=
  ∀ i ≤ n, ‖iteratedDeriv i u x‖ ≤ A*D^i

theorem Scaled.prod (s : ContDiffAt ℝ ∞ u x) (t : ContDiffAt ℝ ∞ v x)
    (a : Scaled n D A u x) (b : Scaled n D A v x) :
    Scaled n D A (fun y ↦ (u y, v y)) x := by
  intro i hi
  rw [pair_at s t, Prod.norm_def]
  exact max_le (a i hi) (b i hi)

theorem Scaled.weaken (a : Scaled n D A u x) (d : 0 ≤ D) (le : A ≤ B) :
    Scaled n D B u x :=
  fun i hi ↦ (a i hi).trans (mul_le_mul_of_nonneg_right le (pow_nonneg d _))

theorem compact_derivatives (k : IsCompact K) (s : ∀ y ∈ K, ContDiffAt ℝ ∞ φ y)
    (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ i ≤ n, ‖iteratedFDeriv ℝ i φ y‖ ≤ B := by
  have bound (i : ℕ) : ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ i φ y‖ ≤ C :=
    k.exists_bound_of_continuousOn fun y hy ↦
      ((s y hy).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose C h using bound
  refine ⟨∑ i ∈ Finset.range (n+1), |C i|, by positivity, ?_⟩
  intro y hy i hi
  exact ((h i y hy).trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.mpr hi))

theorem local_comp (s : ContDiffAt ℝ ∞ φ (u x)) (t : ContDiffAt ℝ ∞ u x)
    (outer : ∀ i ≤ n, ‖iteratedFDeriv ℝ i φ (u x)‖ ≤ B)
    (inner : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDeriv i u x‖ ≤ D^i) :
    ‖iteratedDeriv n (φ ∘ u) x‖ ≤ (n.factorial : ℝ)*B*D^n := by
  obtain ⟨T, ht, st⟩ := s.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨U, sub, op, inside⟩ := mem_nhds_iff.mp ht
  obtain ⟨L, hl, sl⟩ := t.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨I, inc, oi, hx⟩ := mem_nhds_iff.mp
    (inter_mem hl (t.continuousAt.preimage_mem_nhds (op.mem_nhds inside)))
  have maps : MapsTo u I U := fun _ h ↦ (inc h).2
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    ← iteratedFDerivWithin_of_isOpen n oi hx]
  apply norm_iteratedFDerivWithin_comp_le (st.mono sub) (sl.mono (inc.trans inter_subset_left))
    le_rfl op.uniqueDiffOn oi.uniqueDiffOn maps hx
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i op inside]
    exact outer _ hi
  · intro i p hi
    rw [iteratedFDerivWithin_of_isOpen i oi hx,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact inner _ p hi

theorem compact_composition (k : IsCompact K) (s : ∀ y ∈ K, ContDiffAt ℝ ∞ φ y)
    (n : ℕ) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : ℝ → V} {x D : ℝ}, 0 ≤ D → u x ∈ K →
      ContDiffAt ℝ ∞ u x → Scaled n D A u x → Scaled n D B (φ ∘ u) x := by
  obtain ⟨C, c, h⟩ := compact_derivatives k s n
  have p : 1 ≤ max A 1 := le_max_right _ _
  refine ⟨(n.factorial : ℝ)*C*max A 1 ^ n, by positivity, ?_⟩
  intro u x D d hx sm b i hi
  have est (j) (l : 1 ≤ j) (hj : j ≤ i) :
      ‖iteratedDeriv j u x‖ ≤ (max A 1 * D)^j := by
    rw [mul_pow]
    refine (b _ (hj.trans hi)).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg d _))
    exact (le_max_left _ _).trans (le_self_pow₀ p (by omega))
  refine (local_comp (s _ hx) sm (fun j hj ↦ h _ hx j (hj.trans hi)) est).trans ?_
  rw [mul_pow, ← mul_assoc]
  gcongr

theorem bound_composition (k : IsCompact K) (s : ∀ y ∈ K, ContDiffAt ℝ ∞ φ y)
    (n : ℕ) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {I : Set ℝ} {u : ℝ → V}, Bound I n u A →
      MapsTo u I K → Bound I n (φ ∘ u) B := by
  obtain ⟨B, p, h⟩ := compact_composition k s n A
  refine ⟨B, p, ?_⟩
  intro I u b m
  refine ⟨fun x hx ↦ (s _ (m hx)).comp x (b.smooth _ hx), p, ?_⟩
  intro x hx i hi
  have z : Scaled n 1 A u x := fun j hj ↦ by simpa using b.jets.2 x hx j hj
  simpa using h zero_le_one (m hx) (b.smooth x hx) z i hi

end Submersion.Factorization.Bony
