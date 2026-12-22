module

public import Submersion.Factorization.Compression.Lines

/-!
# Orienting the components of an open subset of the line
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : ℝ → H} {I : Set ℝ}

theorem on_interval (op : IsOpen I) (c : I.OrdConnected) (ne : I.Nonempty)
    (loc : ∀ x ∈ I, ∃ U u, x ∈ U ∧ Direction f U u) : ∃ u, Direction f I u := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨A, a, ha, d⟩ := loc x hx
  let P (y z : ℝ) := ∃ U u, y ∈ U ∧ z ∈ U ∧ Direction f U u
  have nearby (y) (hy : y ∈ I) : ∀ᶠ z in 𝓝[I] y, P y z := by
    obtain ⟨U, u, h, b⟩ := loc y hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds (b.op.mem_nhds h)] with z hz
    exact ⟨U,u,h,hz,b⟩
  have tr (y z w) (_ : y ∈ I) (_ : z ∈ I) (_ : w ∈ I) : P y z → P z w → P y w := by
    rintro ⟨U,u,hy,hz,b⟩ ⟨V,v,hz',hw,e⟩
    obtain ⟨v',g⟩ := b.glue e (x := z) ⟨hz,hz'⟩
    exact ⟨U ∪ V, v', Or.inl hy, Or.inr hw, g⟩
  have sym (y z) (_ : y ∈ I) (_ : z ∈ I) : P y z → P z y := by
    rintro ⟨U,u,hy,hz,b⟩
    exact ⟨U,u,hz,hy,b⟩
  have anchored (y) (hy : y ∈ I) :
      ∃ U u, x ∈ U ∧ y ∈ U ∧ Direction f U u ∧ u x = a x := by
    obtain ⟨U,u,g,h,e⟩ := c.isPreconnected.induction₂ P nearby tr sym hx hy
    obtain ⟨v,b,w⟩ := d.align e (x := x) ⟨ha,g⟩
    exact ⟨U,v,g,h,b,w ⟨ha,g⟩⟩
  choose! U u first second good fixed using anchored
  let v (t) := u t t
  refine ⟨v, op, c, ?_, fun t h ↦ (good t h).unit _ (second t h),
    fun t h ↦ (good t h).span _ (second t h)⟩
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have h := (good t ht).op.mem_nhds (second t ht)
  apply ((good t ht).cont.continuousAt h).congr
  filter_upwards [op.mem_nhds ht, h] with y hy hy'
  exact ((good t ht).agree (good y hy) (x := x) ⟨first t ht, first y hy⟩
    ((fixed t ht).trans (fixed y hy).symm) ⟨hy', second y hy⟩).symm

theorem orient (op : IsOpen I) (loc : ∀ x ∈ I, ∃ U u, x ∈ U ∧ Direction f U u) :
    ∃ u : ℝ → H, ∀ x ∈ I, ContinuousAt u x ∧ ‖u x‖ = 1 ∧
      ∃ r : ℝ, r ≠ 0 ∧ f x = r • u x := by
  have one (U : Set ℝ) (h : ∃ t ∈ I, connectedComponentIn I t = U) :
      ∃ u, Direction f U u := by
    obtain ⟨t,ht,rfl⟩ := h
    exact on_interval op.connectedComponentIn isPreconnected_connectedComponentIn.ordConnected
      ⟨t, mem_connectedComponentIn ht⟩ fun _ x ↦ loc _ (connectedComponentIn_subset _ _ x)
  choose! u good using one
  let v (x : ℝ) := u (connectedComponentIn I x) x
  refine ⟨v, fun t ht ↦ ?_⟩
  have b := good _ ⟨t, ht, rfl⟩
  have m := mem_connectedComponentIn ht
  refine ⟨?_, b.unit _ m, b.span _ m⟩
  apply (b.cont.continuousAt (b.op.mem_nhds m)).congr
  filter_upwards [b.op.mem_nhds m] with x hx
  exact congrArg (fun U ↦ u U x) (connectedComponentIn_eq hx)

end Submersion.Factorization.Compression
