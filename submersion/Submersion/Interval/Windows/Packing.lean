module

public import Submersion.Interval.Windows.Pasting

/-!
# A two-color interval cover by maximal disjoint balls

The short balls are one color. The connected components left after
removing their centers give the other color. The midpoint of any
long segment in a component would force a center strictly inside it.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Metric

variable {σ : ℝ → ℝ} {T : Set ℝ} {x y : ℝ}

namespace Gauge

theorem op (g : Gauge σ) : IsOpen (active σ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [isOpen_Ioo.mem_nhds hx.1, ball_mem_nhds x hx.2] with y hy h
  rw [mem_ball] at h
  exact ⟨hy, by linarith only [g.lip y hy x hx.1, h, hx.2]⟩

theorem separated_open (g : Gauge σ) (sub : T ⊆ active σ) (sep : T.Pairwise (Apart σ)) :
    IsOpen (active σ \ T) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases near : ∃ z ∈ T, dist x z < σ z
  · obtain ⟨z, hz, p⟩ := near
    have ne : x ≠ z := by rintro rfl; exact hx.2 hz
    filter_upwards [g.op.mem_nhds hx.1, isOpen_ball.mem_nhds (mem_ball.mpr p),
      eventually_ne_nhds ne] with y hy h n
    refine ⟨hy, fun h' ↦ ?_⟩
    have a := sep h' hz n
    rw [mem_ball] at h
    unfold Apart at a
    linarith only [h, a, (sub h').2]
  · filter_upwards [g.op.mem_nhds hx.1, ball_mem_nhds x
      (show 0 < σ x / 2 by linarith [hx.1.2])] with y hy h
    refine ⟨hy, fun h' ↦ near ⟨y, h', ?_⟩⟩
    rw [mem_ball] at h
    rw [dist_comm]
    linarith only [g.lip y hy.1 x hx.1.1, h, hx.1.2]

theorem packing (g : Gauge σ) :
    ∃ T, Collars (active σ) T σ ∧ ∀ x ∈ active σ, ∃ z ∈ T, dist x z ≤ 3*σ x := by
  let S := {T : Set ℝ | T ⊆ active σ ∧ T.Pairwise (Apart σ)}
  have chain (c : Set (Set ℝ)) (sub : c ⊆ S) (ord : IsChain (· ⊆ ·) c) :
      ∃ t ∈ S, ∀ s ∈ c, s ⊆ t := by
    refine ⟨⋃₀ c, ⟨sUnion_subset fun _ ht ↦ (sub ht).1, ?_⟩,
      fun _ ht ↦ subset_sUnion_of_mem ht⟩
    intro x hx y hy ne
    obtain ⟨U, u, hu⟩ := mem_sUnion.mp hx
    obtain ⟨V, v, hv⟩ := mem_sUnion.mp hy
    obtain ⟨W, w, l, r⟩ := ord.directedOn U u V v
    exact (sub w).2 (l hu) (r hv) ne
  obtain ⟨T, maxT⟩ := zorn_subset S chain
  obtain ⟨sub, sep⟩ := maxT.1
  refine ⟨T, ⟨sub, g.separated_open sub sep, fun z hz ↦ (sub hz).2, sep⟩, ?_⟩
  intro x hx
  by_contra! far
  have add : insert x T ∈ S := by
    refine ⟨insert_subset hx sub, sep.insert ?_⟩
    intro y hy _
    have le : σ x + σ y ≤ dist x y := by
      linarith only [far y hy, g.lip x hx.1 y (sub hy).1, hx.2]
    exact ⟨le, by rwa [Apart, dist_comm, add_comm]⟩
  have mem : x ∈ T := maxT.le_of_ge add (subset_insert x T) (mem_insert _ _)
  have h := far x mem
  rw [dist_self] at h
  linarith only [h, hx.2]

theorem short (g : Gauge σ) (cover : ∀ t ∈ active σ, ∃ z ∈ T, dist t z ≤ 3*σ t)
    (seg : uIcc x y ⊆ active σ \ T) : dist x y ≤ 8*σ x := by
  let t := (x+y)/2
  have m : t ∈ uIcc x y := by
    unfold t
    rw [mem_uIcc]
    rcases le_total x y with e | e
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have half : dist x t = dist x y/2 := by
    rw [Real.dist_eq, Real.dist_eq, show x - t = (x-y)/2 by unfold t; ring, abs_div]
    norm_num
  have h := g.lip x (seg left_mem_uIcc).1.1 t (seg m).1.1
  obtain ⟨z, hz, e⟩ := cover t (seg m).1
  by_contra! gt
  have close : |(x+y)/2 - z| < |x-y|/2 := by
    have ne : dist t z < dist x y/2 := by
      linarith only [gt, h, half, e, show 0 ≤ dist x y from dist_nonneg]
    rwa [Real.dist_eq, Real.dist_eq] at ne
  apply (seg (show z ∈ uIcc x y from ?_)).2 hz
  rw [mem_uIcc]
  rcases le_total x y with xy | yx
  · rw [abs_of_nonpos (sub_nonpos.mpr xy)] at close
    left
    constructor <;> linarith [(abs_lt.mp close).1, (abs_lt.mp close).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr yx)] at close
    right
    constructor <;> linarith [(abs_lt.mp close).1, (abs_lt.mp close).2]

theorem comparable (g : Gauge σ) (hx : x ∈ large) (hy : y ∈ large)
    (h : dist x y ≤ 8*σ x) : σ y ≤ 2*σ x := by
  linarith only [g.lip _ hx _ hy, h, g.nonneg _ hx]

end Gauge

end Submersion.Interval.Windows
