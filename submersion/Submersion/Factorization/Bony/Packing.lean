module

public import Submersion.Factorization.Bony.Atlas
public import Submersion.Interval.Windows.Ordinary

/-!
# Disjoint collars centered at large values

A maximal separated set of admissible points leaves components
short enough to use one chart each. That chart is valid across
both adjoining collars, including the endpoints of the component.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Assembly Interval.Windows
open scoped Classical

variable {f σ : ℝ → ℝ} {n M : ℕ} {A c ε : ℝ} {T : Set ℝ}

theorem shrink (g : Gauge σ) (e : ε ∈ Ioc (0:ℝ) (1/2)) :
    Gauge (fun t ↦ ε*σ t) ∧ active (fun t ↦ ε*σ t) = active σ := by
  have p := e.1
  constructor
  · constructor
    · exact fun x hx ↦ mul_nonneg p.le (g.nonneg x hx)
    · intro x hx
      exact (mul_le_of_le_one_right p.le (g.small x hx)).trans (by linarith [e.2])
    · intro x hx y hy
      have d : 0 ≤ dist x y := dist_nonneg
      linarith only [mul_le_mul_of_nonneg_left (g.lip x hx y hy) p.le,
        mul_le_of_le_one_left d (show ε ≤ 1 by linarith [e.2])]
  · ext t
    simp only [active, mem_ofPred_eq, mul_pos_iff_of_pos_left p]

theorem packing (h : Cover f σ n M A c) (e : ε ∈ Ioc (0:ℝ) (1/2)) :
    ∃ T, Collars (active σ) T (fun z ↦ ε*σ z) ∧ (∀ z ∈ T, ample f σ M c z) ∧
      ∀ x ∈ active σ, ∃ z ∈ T, dist x z ≤ 3*σ x := by
  let R (z) := ε * σ z
  let U := {z ∈ active σ | ample f σ M c z}
  let S := {T : Set ℝ | T ⊆ U ∧ T.Pairwise (Apart R)}
  have chain (C : Set (Set ℝ)) (sub : C ⊆ S) (ord : IsChain (· ⊆ ·) C) :
      ∃ t ∈ S, ∀ s ∈ C, s ⊆ t := by
    refine ⟨⋃₀ C, ⟨sUnion_subset fun _ ht ↦ (sub ht).1, ?_⟩,
      fun _ ht ↦ subset_sUnion_of_mem ht⟩
    intro x hx y hy ne
    obtain ⟨U, u, hu⟩ := mem_sUnion.mp hx
    obtain ⟨V, v, hv⟩ := mem_sUnion.mp hy
    obtain ⟨W, w, l, r⟩ := ord.directedOn U u V v
    exact (sub w).2 (l hu) (r hv) ne
  obtain ⟨T, maxT⟩ := zorn_subset S chain
  obtain ⟨sub, sep⟩ := maxT.1
  obtain ⟨g, eq⟩ := shrink h.gauge e
  have inc : T ⊆ active σ := fun _ hz ↦ (sub hz).1
  have op : IsOpen (active σ \ T) := by
    rw [← eq]
    exact g.separated_open (by rwa [eq]) sep
  refine ⟨T, ⟨inc, op, fun _ hz ↦ mul_pos e.1 (inc hz).2, sep⟩,
    fun _ hz ↦ (sub hz).2, ?_⟩
  intro x hx
  obtain ⟨z, hz, high, near⟩ := h.dense x hx
  by_contra! far
  have add : insert z T ∈ S := by
    refine ⟨insert_subset ⟨hz, high⟩ sub, sep.insert ?_⟩
    intro y hy _
    have le : R z + R y ≤ dist z y := by
      have up (t) (ht : t ∈ active σ) : R t ≤ (1/2)*σ t :=
        mul_le_mul_of_nonneg_right e.2 ht.2.le
      linarith only [far y hy, h.gauge.lip x hx.1 z hz.1, h.gauge.lip x hx.1 y (inc hy).1,
        dist_triangle x z y, near, hx.2, up z hz, up y (inc hy)]
    exact ⟨le, by rwa [Apart, dist_comm, add_comm]⟩
  have mem : z ∈ T := maxT.le_of_ge add (subset_insert _ _) (mem_insert _ _)
  linarith only [far z mem, near, hx.2]

structure Family (f σ : ℝ → ℝ) (n M : ℕ) (A : ℝ) (T : Set ℝ)
    (F : ℝ → ℝ → ℂ) : Prop where
  valid : ∀ x ∈ active σ, ∀ y, dist y x < 2*σ x → LiftAt f n M A (σ x) (F x) y
  fixed : ∀ x ∈ active σ \ T, ∀ᶠ y in 𝓝 x, F y = F x

theorem family (h : Cover f σ n M A c) (a : 0 ≤ A)
    (sep : Collars (active σ) T (fun z ↦ ε*σ z))
    (mesh : ∀ x ∈ active σ, ∃ z ∈ T, dist x z ≤ 3*σ x) :
    ∃ F, Family f σ n M (A*2^M) T F := by
  let U := active σ \ T
  let r (x) := if x ∈ U then center (connectedComponentIn U x) else x
  choose! F chart using h.chart
  refine ⟨fun x ↦ F (r x), ?_, ?_⟩
  · intro x hx y hy
    have data : r x ∈ active σ ∧ dist x (r x) ≤ 8*σ x ∧ dist (r x) x ≤ 8*σ (r x) := by
      by_cases m : x ∈ U
      · have left := mem_connectedComponentIn m
        have right : r x ∈ connectedComponentIn U x := by
          rw [show r x = center (connectedComponentIn U x) by simp [r, m]]
          exact center_mem ⟨x, left⟩
        have convex : (connectedComponentIn U x).OrdConnected :=
          isPreconnected_connectedComponentIn.ordConnected
        exact ⟨(connectedComponentIn_subset U x right).1,
          h.gauge.short mesh ((convex.uIcc_subset left right).trans
            (connectedComponentIn_subset U x)),
          h.gauge.short mesh ((convex.uIcc_subset right left).trans
            (connectedComponentIn_subset U x))⟩
      · simpa [r, m, hx] using (show 0 ≤ 8*σ x by linarith [hx.2])
    obtain ⟨m, forward, back⟩ := data
    have bound := h.gauge.comparable m.1 hx.1 back
    have inside : dist y (r x) < 16*σ (r x) := by
      linarith only [hy, back, bound, m.2, dist_triangle y x (r x), dist_comm x (r x)]
    have v := chart _ m y inside
    exact ⟨v.smooth, v.square, v.jets.adjust a m.2.le hx.2.le (by norm_num : (1:ℝ) ≤ 2)
      (h.gauge.comparable hx.1 m.1 forward)⟩
  · intro x hx
    have left := mem_connectedComponentIn (show x ∈ U from hx)
    filter_upwards [sep.op.connectedComponentIn.eventually_mem left] with y hy
    have m := connectedComponentIn_subset U x hy
    have eq : connectedComponentIn U x = connectedComponentIn U y := connectedComponentIn_eq hy
    simp only [r, ite_eq_left m, ite_eq_left (show x ∈ U from hx), eq]

end Submersion.Factorization.Bony
