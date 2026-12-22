module

public import Submersion.Formal.Generators.Kernel
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The planar formal bound

Every minimal list of exact columns becomes a basis of its
Taylor image. This includes the empty list and the zero row.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Generators

open Set Module

variable {q s : ℕ} {a : Fin q → Base 2} {c : Fin s → Fin q → Series 2}

theorem independent (size : count a = s)
    (gen : Submodule.span (Series 2) (range c) = taylorImage a) :
    LinearIndependent (Series 2) c := by
  let T := Fintype.linearCombination (Series 2) c
  have im : T.range = taylorImage a := (Fintype.range_linearCombination _ c).trans gen
  have sat : Saturated T.range := im.symm ▸ saturated a
  have h : T.ker = ⊥ := kernel_zero sat (fun f hf ↦
    split_relation size gen (by
      rw [← Fintype.linearCombination_apply]
      exact hf))
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  rw [← Fintype.linearCombination_apply] at hf
  have z : f ∈ T.ker := hf
  rw [h, Submodule.mem_bot] at z
  exact congrFun z i

theorem basis (a : Fin q → Base 2) :
    Nonempty (Basis (Fin (count a)) (Series 2) (taylorImage a)) ∧ count a ≤ q := by
  obtain ⟨c,hc⟩ := minimal_columns a
  have li := independent rfl hc.span
  have k := li.fintype_card_le_finrank
  rw [finrank_pi, Fintype.card_fin, Fintype.card_fin] at k
  refine ⟨?_, k⟩
  rw [← hc.span]
  exact ⟨Basis.span li⟩

/-- Finite freeness and the width bound for the actual Taylor image. -/
theorem planar (a : Fin q → Base 2) :
    Module.Free (Series 2) (taylorImage a) ∧ Module.Finite (Series 2) (taylorImage a) ∧
      finrank (Series 2) (taylorImage a) = count a ∧ count a ≤ q := by
  obtain ⟨⟨b⟩, size⟩ := basis a
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b,
    (finrank_eq_card_basis b).trans (Fintype.card_fin _), size⟩

end Submersion.Formal.Generators
