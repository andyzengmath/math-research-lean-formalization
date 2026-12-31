module

public import GlobalResolutions.UpperRamps

@[expose] public section

/-!
# The two paths on an upper height face

Decreasing time traverses the front simplex followed by the back simplex.
Both formulas include the shared vertex at the seam.
-/

namespace GlobalResolutions.Kernel.Upper

open Igusa

variable {a b : ℕ} {x : Times a} {y : Times b} {t : ℝ} {u : Times (a + b + 2)}

private theorem tail_front {v : Times (a + 1)} (hf : ∀ i, u (frontPos b i) = v i)
    (hb : ∀ j, u (backPos a j) = 0) (hv : ∀ i, 0 ≤ v i) :
    tailMax u = (frontFace a b).map (tailMax v) := by
  funext k
  rcases pos_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [map_front_front]
    apply le_antisymm
    · refine Finset.sup'_le Finset.nonempty_Ici _ fun k hk => ?_
      rcases pos_cases k with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · rw [hf]
        have h := Finset.mem_Ici.mp hk
        exact Finset.le_sup' v (Finset.mem_Ici.mpr (show i ≤ l from h))
      · rw [hb]
        exact Finset.le_sup'_of_le v (Finset.mem_Ici.mpr le_rfl) (hv i)
    · refine Finset.sup'_le Finset.nonempty_Ici _ fun k hk => ?_
      have h := Finset.mem_Ici.mp hk
      exact Finset.le_sup'_of_le u
        (Finset.mem_Ici.mpr (show frontPos b i ≤ frontPos b k from h)) (hf k).ge
  · rw [map_front_back]
    refine Finset.sup'_eq_of_forall Finset.nonempty_Ici _ fun k hk => ?_
    rcases pos_cases k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ((front_lt_back l j).not_ge (Finset.mem_Ici.mp hk)).elim
    · exact hb l

private theorem tail_back {v : Times (b + 1)} (hx : x ∈ cube a)
    (hf : ∀ i, u (frontPos b i) = heights x i) (hb : ∀ j, u (backPos a j) = v j)
    (hv : ∀ j, v j ≤ 1) : tailMax u = (backFace a b).map (tailMax v) := by
  funext k
  rcases pos_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [map_back_front]
    apply le_antisymm
    · refine Finset.sup'_le Finset.nonempty_Ici _ fun k _ => ?_
      rcases pos_cases k with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact (hf l).le.trans (heights_bounds hx l).2
      · exact (hb l).le.trans (hv l)
    · have h : frontPos b i ≤ frontPos b (Fin.last a) := Fin.le_last i
      refine Finset.le_sup'_of_le u (Finset.mem_Ici.mpr h) ?_
      simp [hf, heights]
  · rw [map_back_back]
    apply le_antisymm
    · refine Finset.sup'_le Finset.nonempty_Ici _ fun k hk => ?_
      rcases pos_cases k with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ((front_lt_back l j).not_ge (Finset.mem_Ici.mp hk)).elim
      · rw [hb]
        exact Finset.le_sup' v (Finset.mem_Ici.mpr (backPos_le_iff.mp (Finset.mem_Ici.mp hk)))
    · refine Finset.sup'_le Finset.nonempty_Ici _ fun k hk => ?_
      exact Finset.le_sup'_of_le u
        (Finset.mem_Ici.mpr (backPos_le_iff.mpr (Finset.mem_Ici.mp hk))) (hb k).ge

/-- The later times give the path on the front simplex. -/
theorem theta_front (hx : x ∈ cube a) (hy : y ∈ cube b) (ht : 0 ≤ t) :
    theta (frontTime (seam a b) t, (heightIndex a b).insertNth 1 (Fin.append x y)) =
      (frontFace a b).map (theta (t, x)) := by
  refine tail_front (coordinate_front_front x y t) (coordinate_front_back x hy ht) ?_
  exact fun i => le_min (heights_bounds hx i).1 (le_max_left _ _)

/-- The earlier times give the path on the back simplex. -/
theorem theta_back (hx : x ∈ cube a) (hy : y ∈ cube b) (ht : t ≤ 1) :
    theta (backTime (seam a b) t, (heightIndex a b).insertNth 1 (Fin.append x y)) =
      (backFace a b).map (theta (t, y)) := by
  refine tail_back hx (coordinate_back_front hx y ht) (coordinate_back_back x y t) ?_
  exact fun j => (min_le_left _ _).trans (heights_bounds hy j).2

theorem theta_seam (hx : x ∈ cube a) (hy : y ∈ cube b) :
    theta (seam a b, (heightIndex a b).insertNth 1 (Fin.append x y)) =
      Bar.vertex ((frontFace a b).vertices (Fin.last (a + 1))) := by
  have h : Bar.vertex (0 : Fin (b + 2)) = 0 := by
    funext i
    simp [Bar.vertex]
  rw [shared_vertex, ← Bar.Face.map_vertex, h]
  simpa only [backTime, mul_one, theta_end hy] using theta_back hx hy (le_refl 1)

end GlobalResolutions.Kernel.Upper
