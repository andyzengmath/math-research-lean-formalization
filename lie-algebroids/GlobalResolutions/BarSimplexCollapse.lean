module

public import GlobalResolutions.BarSimplexMap

@[expose] public section

/-!
# Faces and codegeneracies in ordered coordinates

A repeated vertex annihilates the corresponding tangent direction.
The elementary codegeneracy with index i deletes coordinate i, with
both indices starting at zero.
-/

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar.SimplexMap

variable {p q : ℕ} (σ : SimplexMap p q)

@[simp] theorem linear_face (e : Face p q) : linear e.simplex = e.linear := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin q)).ext
  intro i
  change linear e.simplex _ = e.linear _
  rw [linear_basis, ← vertex_step, map_sub, Face.simplex_apply, Face.simplex_apply,
    ← e.map_vertex, ← e.map_vertex, e.map_eq_linear_add, e.map_eq_linear_add,
    add_sub_add_right_eq_sub]

@[simp] theorem map_face (e : Face p q) (x : Times q) : map e.simplex x = e.map x := by
  rw [map, linear_face, e.map_eq_linear_add]
  rfl

@[simp] theorem linear_top (x : Times p) : linear (Face.top p) x = x := by
  rw [Face.top, linear_face, Face.linear_whole]

@[simp] theorem map_top (x : Times p) : map (Face.top p) x = x := by
  rw [Face.top, map_face, Face.map_whole]

theorem linear_single (i : Fin q) :
    σ.linear (Pi.single i 1) = vertex (σ i.succ) - vertex (σ i.castSucc) := by
  rw [← Pi.basisFun_apply, linear_basis]

theorem linear_zero_of_repeat (i : Fin q) (hi : σ i.castSucc = σ i.succ) :
    σ.linear (Pi.single i 1) = 0 := by
  rw [linear_single, hi, sub_self]

/-- Every noninjective simplex has a collapsed coordinate, without a choice of factorization. -/
theorem exists_collapsed (h : ¬ StrictMono σ) :
    ∃ i : Fin q, σ i.castSucc = σ i.succ ∧ σ.linear (Pi.single i 1) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Fin.strictMono_iff_lt_succ.mpr h)
  have he := le_antisymm (SSet.stdSimplex.monotone_apply σ (Fin.castSucc_lt_succ (i := i)).le)
    (le_of_not_gt hi)
  exact ⟨i, he, σ.linear_zero_of_repeat i he⟩

theorem map_add_of_repeat (i : Fin q) (hi : σ i.castSucc = σ i.succ)
    (x : Times q) (s : ℝ) : σ.map (x + s • Pi.single i 1) = σ.map x := by
  rw [map, map_add, map_smul, σ.linear_zero_of_repeat i hi, smul_zero, add_zero, map]

theorem linear_between {i : Fin p} {j : Fin q} (hl : σ j.castSucc ≤ i.castSucc)
    (hr : i.castSucc < σ j.succ) (v : Times q) : σ.linear v i = v j := by
  let π : Fin p → Times p →L[ℝ] ℝ := ContinuousLinearMap.proj
  have he : (π i).comp σ.linear = ContinuousLinearMap.proj j := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin q)).ext
    intro k
    change σ.linear ((Pi.basisFun ℝ (Fin q)) k) i = (Pi.basisFun ℝ (Fin q)) k j
    rw [linear_basis, Pi.basisFun_apply, Pi.single_apply]
    have hm := SSet.stdSimplex.monotone_apply σ
    rcases lt_trichotomy k j with h | rfl | h
    · have hk := (hm (Fin.succ_le_castSucc_iff.mpr h)).trans hl
      have hk' := (hm (Fin.castSucc_lt_succ (i := k)).le).trans hk
      simp [vertex, not_lt.mpr hk, not_lt.mpr hk', h.ne']
    · simp [vertex, hr, not_lt.mpr hl]
    · have hk := hr.trans_le (hm (Fin.succ_le_castSucc_iff.mpr h))
      have hk' := hk.trans_le (hm (Fin.castSucc_lt_succ (i := k)).le)
      simp [vertex, hk, hk', h.ne]
  exact DFunLike.congr_fun he v

theorem map_between {i : Fin p} {j : Fin q} (hl : σ j.castSucc ≤ i.castSucc)
    (hr : i.castSucc < σ j.succ) (x : Times q) : σ.map x i = x j := by
  have h := (SSet.stdSimplex.monotone_apply σ (Fin.zero_le j.castSucc)).trans hl
  simp [map, σ.linear_between hl hr, vertex, not_lt.mpr h]

/-- The elementary codegeneracy as a simplex of the standard simplicial set. -/
def collapse (i : Fin (p + 1)) : SimplexMap p (p + 1) :=
  (Δ[p] : SSet.{0}).σ i (Face.top p)

@[simp] theorem collapse_apply (i : Fin (p + 1)) (j : Fin (p + 2)) :
    collapse i j = i.predAbove j := rfl

theorem map_collapse (i : Fin (p + 1)) (x : Times (p + 1)) (j : Fin p) :
    (collapse i).map x j = x (i.succAbove j) := by
  rcases lt_or_ge j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    apply map_between
    · exact le_of_eq (Fin.predAbove_castSucc_of_le i _ h.le)
    · rw [collapse_apply, Fin.predAbove_succ_of_lt _ _ h]
      simp [Fin.lt_def]
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    have h' := h.trans_lt (Fin.castSucc_lt_succ (i := j))
    apply map_between
    · rw [collapse_apply, Fin.predAbove_castSucc_of_lt _ _ h']
      simp
    · rw [collapse_apply, Fin.predAbove_succ_of_le _ _ h'.le]
      exact Fin.castSucc_lt_succ

theorem linear_collapse (i : Fin (p + 1)) (v : Times (p + 1)) (j : Fin p) :
    (collapse i).linear v j = v (i.succAbove j) := by
  have h : (collapse i).map v - (collapse i).map 0 = (collapse i).linear v := by
    rw [map, map, map_zero (collapse i).linear, zero_add, add_sub_cancel_right]
  rw [← h, Pi.sub_apply, map_collapse, map_collapse, Pi.zero_apply, sub_zero]

theorem collapse_kills (i : Fin (p + 1)) :
    (collapse i).linear (Pi.single i 1) = 0 := by
  apply linear_zero_of_repeat
  rw [collapse_apply, collapse_apply, Fin.predAbove_castSucc_of_le _ _ le_rfl,
    Fin.predAbove_succ_of_le _ _ le_rfl]

end GlobalResolutions.Kernel.Bar.SimplexMap
