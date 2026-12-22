module

public import Submersion.Formal.Generators.Minimal
public import Mathlib.RingTheory.Nakayama

/-!
# The kernel of a minimal presentation is zero

A vector of coefficients is a linear combination of the two
variables. Use saturation to make both coefficient vectors
relations, then apply Nakayama to the finitely generated kernel.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Generators

open MvPowerSeries

variable {q s : ℕ} {T : (Fin s → Series 2) →ₗ[Series 2] (Fin q → Series 2)}

theorem cross {u v : Fin q → Series 2} (e : indet 0 • u + indet 1 • v = 0) :
    ∃ w, indet 0 • w = v ∧ indet 1 • w = -u := by
  have h : indet 1 • v = indet 0 • (-u) := by
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right e
  choose w hw using fun i ↦ shift_series (u := v i) (v := (-u) i) (congrFun h i)
  have eq : v = indet 0 • w := funext hw
  refine ⟨w, eq.symm, ?_⟩
  rw [eq, smul_comm (indet 1)] at h
  funext j
  exact mul_left_cancel₀ (var_ne_zero 0) (congrFun h j)

theorem improve (sat : Saturated T.range) {f u v : Fin s → Series 2}
    (hf : f ∈ T.ker) (e : f = indet 0 • u + indet 1 • v) :
    ∃ g ∈ T.ker, ∃ k ∈ T.ker, f = indet 0 • g + indet 1 • k := by
  rw [LinearMap.mem_ker, e, map_add, map_smul, map_smul] at hf
  obtain ⟨w, a, b⟩ := cross hf
  obtain ⟨t, ht⟩ := sat w ⟨v, a.symm⟩ ⟨-u, by rw [map_neg, b]⟩
  refine ⟨u + indet 1 • t, ?_, v - indet 0 • t, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_add, map_smul, ht, b, add_neg_cancel]
  · rw [LinearMap.mem_ker, map_sub, map_smul, ht, a, sub_self]
  rw [e, smul_add, smul_sub, smul_comm (indet 1) (indet 0)]
  abel

def maximal : Ideal (Series 2) := RingHom.ker constantCoeff

theorem var_mem (i : Fin 2) : indet i ∈ maximal := constantCoeff_X i

theorem radical : maximal ≤ Ring.jacobson (Series 2) := by
  intro u h
  change constantCoeff u = 0 at h
  refine Ring.mem_jacobson_iff.mpr (fun v ↦ isUnit_iff_constantCoeff.mpr ?_)
  rw [map_add, map_mul, h, zero_mul, zero_add, map_one]
  exact isUnit_one

theorem kernel_zero (sat : Saturated T.range)
    (parts : ∀ f ∈ T.ker, ∃ u v, f = indet 0 • u + indet 1 • v) : T.ker = ⊥ := by
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson maximal T.ker
    (IsNoetherian.noetherian _) ?_ radical
  intro f hf
  obtain ⟨u,v,e⟩ := parts f hf
  obtain ⟨g,hg,k,hk,d⟩ := improve sat hf e
  rw [d]
  exact Submodule.add_mem _ (Submodule.smul_mem_smul (var_mem 0) hg)
    (Submodule.smul_mem_smul (var_mem 1) hk)

end Submersion.Formal.Generators
