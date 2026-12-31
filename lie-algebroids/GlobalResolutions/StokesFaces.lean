module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.OrderedSlice

@[expose] public section

/-!
# Ordered time slices and simplex faces

The two ends of a time slice omit consecutive vertices. At an
interior face the shared time moves both copies together, while the
constant coordinate on an exterior face has zero tangent.
-/

namespace GlobalResolutions.Kernel.Stokes

open Bar.Face (omitVertex map_omitVertex)
open OrderedSlice (upper lower)

variable {n : ℕ}

private theorem remove_map (i : Fin (n + 1)) (k : Fin (n + 2))
    (hl : i.castSucc ≤ k) (hr : k ≤ i.succ) (t : Times n) :
    i.removeNth ((omitVertex k).map t) = t := by
  funext a
  rw [Fin.removeNth_apply, map_omitVertex]
  rcases lt_or_ge a.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,
      ite_eq_left ((Fin.castSucc_lt_castSucc_iff.mpr h).trans_le hl), Fin.snoc_castSucc]
  · have hk : k ≤ a.succ.castSucc := by
      rw [Fin.castSucc_succ]
      exact hr.trans (Fin.succ_le_succ_iff.mpr h)
    rw [Fin.succAbove_of_le_castSucc _ _ h, ite_eq_right (not_lt.mpr hk), Fin.cons_succ]

/-- The upper trace repeats the preceding time or inserts one at the start. -/
theorem insert_upper (i : Fin (n + 1)) (t : Times n) :
    i.insertNth (upper i t) t = (omitVertex i.castSucc).map t := by
  refine Fin.insertNth_eq_iff.mpr
    ⟨?_, (remove_map i i.castSucc le_rfl Fin.castSucc_lt_succ.le t).symm⟩
  rw [map_omitVertex, ite_eq_right (lt_irrefl _)]
  cases i using Fin.cases <;> simp [upper]

/-- The lower trace repeats the next time or inserts zero at the end. -/
theorem insert_lower (i : Fin (n + 1)) (t : Times n) :
    i.insertNth (lower i t) t = (omitVertex i.succ).map t := by
  refine Fin.insertNth_eq_iff.mpr
    ⟨?_, (remove_map i i.succ Fin.castSucc_lt_succ.le le_rfl t).symm⟩
  rw [map_omitVertex, ite_eq_left Fin.castSucc_lt_succ]
  cases i using Fin.lastCases <;> simp [lower]

private theorem linear_eq_sub (e : Bar.Face (n + 1) n) (t : Times n) :
    e.linear t = e.map t - e.map 0 := by
  rw [e.map_eq_linear_add, e.map_eq_linear_add, map_zero e.linear, zero_add, add_sub_cancel_right]

theorem linear_upper (i : Fin (n + 1)) (t : Times n) :
    (omitVertex i.castSucc).linear t = i.insertNth ((Fin.cons 0 t : Times (n + 1)) i) t := by
  rw [linear_eq_sub, ← insert_upper, ← insert_upper, ← Fin.insertNth_sub, sub_zero]
  cases i using Fin.cases <;> simp [upper]

theorem linear_lower (i : Fin (n + 1)) (t : Times n) :
    (omitVertex i.succ).linear t = i.insertNth ((Fin.snoc t 0 : Times (n + 1)) i) t := by
  rw [linear_eq_sub, ← insert_lower, ← insert_lower, ← Fin.insertNth_sub, sub_zero]
  cases i using Fin.lastCases <;> simp [lower]

private theorem insert_single (i : Fin (n + 1)) (a : Fin n) (b : ℝ) :
    i.insertNth b (Pi.single a 1) =
      (Pi.single i b + Pi.single (i.succAbove a) 1 : Times (n + 1)) := by
  funext j
  rcases i.eq_self_or_eq_succAbove j with h | ⟨k, h⟩ <;> subst j
  · simp [i.ne_succAbove]
  · simp [Pi.single_apply, i.succAbove_ne]

theorem linear_first (a : Fin n) :
    (omitVertex (0 : Fin (n + 2))).linear (Pi.single a 1) = Pi.single a.succ 1 := by
  rw [← Fin.castSucc_zero, linear_upper, Fin.cons_zero, insert_single, Pi.single_zero,
    zero_add, Fin.zero_succAbove]

theorem linear_last (a : Fin n) :
    (omitVertex (Fin.last (n + 1))).linear (Pi.single a 1) = Pi.single a.castSucc 1 := by
  rw [← Fin.succ_last, linear_lower, Fin.snoc_last, insert_single, Pi.single_zero,
    zero_add, Fin.succAbove_last_apply]

/-- At a collision the common time direction is the sum of the two ambient directions. -/
theorem linear_dup (i : Fin n) :
    (omitVertex i.castSucc.succ).linear (Pi.single i 1) =
      Pi.single i.castSucc 1 + Pi.single i.succ 1 := by
  rw [linear_lower, Fin.snoc_castSucc, Pi.single_eq_same, insert_single,
    Fin.succAbove_castSucc_self]

theorem linear_dup_ne (i a : Fin n) (h : a ≠ i) :
    (omitVertex i.castSucc.succ).linear (Pi.single a 1) =
      Pi.single (i.castSucc.succAbove a) 1 := by
  rw [linear_lower, Fin.snoc_castSucc, Pi.single_eq_of_ne h.symm, insert_single,
    Pi.single_zero, zero_add]

theorem linear_dup_ne_succ (i a : Fin n) (h : a ≠ i) :
    (omitVertex i.castSucc.succ).linear (Pi.single a 1) =
      Pi.single (i.succ.succAbove a) 1 := by
  rw [Fin.succ_castSucc, linear_upper, Fin.cons_succ, Pi.single_eq_of_ne h.symm,
    insert_single, Pi.single_zero, zero_add]

end GlobalResolutions.Kernel.Stokes
