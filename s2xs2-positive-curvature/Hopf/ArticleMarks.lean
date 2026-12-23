import Hopf.LimitTorus

/-! # Permutation of the two marked circles of a Cheeger torus -/

open Set

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem connected_marked_subset {n : Vec} {S : Set E} (hs : IsPreconnected S)
    (hD : S ⊆ {q ∈ torus n | Diagonal q}) :
    S ⊆ {q ∈ torus n | q.1 = q.2} ∨ S ⊆ {q ∈ torus n | q.1 = -q.2} := by
  let k (p : E) := dot p.1 p.2
  have hcont : Continuous k := by unfold k dot; fun_prop
  have hsign (p : E) (hp : p ∈ S) :
      (p.1 = p.2 ∧ k p = 1) ∨ (p.1 = -p.2 ∧ k p = -1) := by
    have hu := (hD hp).1.1.2
    rcases (hD hp).2 with he | he
    · exact Or.inl ⟨he, by simpa only [k, he] using hu⟩
    · have hd (v : Vec) : dot (-v) v = -dot v v := by dsimp [dot]; ring
      exact Or.inr ⟨he, by simp only [k, he, hd, hu]⟩
  have h0 (p : E) (hp : p ∈ S) : k p ≠ 0 := by
    rcases hsign p hp with h | h <;> linarith [h.2]
  rcases hs.mapsTo_Ioi_or_Iio hcont.continuousOn h0 with h | h
  · left
    intro p hp
    have hpos : 0 < k p := h hp
    exact ⟨(hD hp).1, ((hsign p hp).resolve_right (fun hz ↦ by linarith [hz.2])).1⟩
  · right
    intro p hp
    have hneg : k p < 0 := h hp
    exact ⟨(hD hp).1, ((hsign p hp).resolve_left (fun hz ↦ by linarith [hz.2])).1⟩

private theorem pair_of_union_eq {α : Type*} {A B C D : Set α} (hu : A ∪ B = C ∪ D)
    (hd : Disjoint C D) (hc : C.Nonempty) (hn : D.Nonempty)
    (ha : A ⊆ C ∨ A ⊆ D) (hb : B ⊆ C ∨ B ⊆ D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  rw [Set.ext_iff] at hu
  rw [Set.disjoint_left] at hd
  simp only [Set.mem_union] at hu
  simp only [Set.subset_def] at ha hb
  simp only [Set.ext_iff]
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hn⟩ := hn
  grind

/-- A homothety takes both marked circles onto those of a single target torus, up to interchange. -/
theorem Pulls.marked_circle_permutation {f g : E → E} {s t c : ℝ} {m x : Vec}
    (e : Pulls (metric s) (metric t) c f) (h : Change f g)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    (hm : dot m m = 1) (hx : dot x x = 1) (hmx : dot m x = 0) :
    ∃ n, dot n n = 1 ∧ ∃ y, dot y y = 1 ∧ dot n y = 0 ∧ f '' torus m = torus n ∧
      ((f '' range (angularLine (x, x) m 1 1) = range (angularLine (y, y) n 1 1) ∧
        f '' range (angularLine (x, -x) m 1 1) = range (angularLine (y, -y) n 1 1)) ∨
       (f '' range (angularLine (x, x) m 1 1) = range (angularLine (y, -y) n 1 1) ∧
        f '' range (angularLine (x, -x) m 1 1) = range (angularLine (y, y) n 1 1))) := by
  obtain ⟨n, hn, hq, hT, hD⟩ := e.marked_torus h hs ht hc hm (marked_bases_mem hx hmx).1
  let y := (f (x, x)).1
  have hy : dot y y = 1 := hq.1.1
  have hny : dot n y = 0 := hq.2.1
  refine ⟨n, hn, y, hy, hny, hT, ?_⟩
  obtain ⟨src, _⟩ := torus_diagonal hm hx hmx
  obtain ⟨tgt, dis⟩ := torus_diagonal hn hy hny
  have choose (A : Set E) (ha : IsConnected A) (hA : A ⊆ {p ∈ torus m | Diagonal p}) :
      f '' A ⊆ range (angularLine (y, y) n 1 1) ∨
      f '' A ⊆ range (angularLine (y, -y) n 1 1) := by
    rw [← diagonal_circle_eq hn hy hny, ← antidiagonal_circle_eq hn hy hny]
    apply connected_marked_subset
    · exact ha.isPreconnected.image f fun p hp ↦
        (h.smooth p (hA hp).1.1).continuousAt.continuousWithinAt
    · rw [← hD]
      exact image_mono hA
  rw [src, tgt, image_union] at hD
  apply pair_of_union_eq hD dis (range_nonempty _) (range_nonempty _)
  · apply choose _ (angular_range_connected _ _ _ _)
    rw [src]
    exact subset_union_left
  · apply choose _ (angular_range_connected _ _ _ _)
    rw [src]
    exact subset_union_right

end Hopf.Ambient.Cheeger.Parametric.Comparison
