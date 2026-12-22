module

public import Submersion.Factorization.ScalarAux.Cutoff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Returning derivative estimates to the original interval
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m i : ℕ}
  {F : ℝ → V} {x z r : ℝ}

def unzoom (m : ℕ) (z r : ℝ) (F : ℝ → V) (t : ℝ) := r^m • F ((t-z)/r)

theorem unzoom_regular (s : ContDiffAt ℝ m F ((x-z)/r)) :
    ContDiffAt ℝ m (unzoom m z r F) x :=
  (s.comp x (f := fun t ↦ (t-z)/r) (by fun_prop)).const_smul _

theorem unzoom_estimate (s : ContDiffAt ℝ m F ((x-z)/r)) (ne : r ≠ 0)
    (small : ‖r‖ ≤ 1) (hi : i ≤ m) :
    ‖iteratedDeriv i (unzoom m z r F) x‖ ≤ ‖iteratedDeriv i F ((x-z)/r)‖ := by
  have finite : (i : WithTop ℕ∞) ≠ ∞ := by
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_injective.ne (ENat.natCast_ne_top _)
  obtain ⟨U, hu, a⟩ := s.contDiffOn (m := i) (by exact_mod_cast hi) (fun h ↦ (finite h).elim)
  obtain ⟨W, sub, op, hx⟩ := mem_nhds_iff.mp hu
  obtain ⟨φ, cut⟩ := cutoff isCompact_singleton op (singleton_subset_iff.mpr hx)
  let G := φ • F
  have sg : ContDiff ℝ i G :=
    cut.mul (by simp) fun t ht ↦ (a.mono sub).contDiffAt (op.mem_nhds ht)
  have eg : G =ᶠ[𝓝 ((x-z)/r)] F := cut.same F (mem_singleton _)
  have eq : unzoom m z r F =ᶠ[𝓝 x] (fun t ↦ r^m • G (r⁻¹ * (t-z))) := by
    have c : Continuous (fun t : ℝ ↦ (t-z)/r) := by fun_prop
    filter_upwards [(c.tendsto x).eventually eg] with t ht
    rw [unzoom, inv_mul_eq_div, ht]
  have b : ContDiff ℝ i (fun t ↦ G (r⁻¹ * (t-z))) :=
    sg.comp (by fun_prop : ContDiff ℝ i (fun t : ℝ ↦ r⁻¹ * (t-z)))
  rw [eq.iteratedDeriv_eq, iteratedDeriv_fun_const_smul b.contDiffAt,
    iteratedDeriv_comp_sub_const i (fun t ↦ G (r⁻¹ * t)), iteratedDeriv_comp_const_smul sg]
  dsimp only
  rw [inv_mul_eq_div, eg.iteratedDeriv_eq, norm_smul, norm_smul, norm_pow, inv_pow,
    norm_inv, norm_pow, ← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← div_eq_mul_inv, div_le_one (pow_pos (norm_pos_iff.mpr ne) i)]
  exact pow_le_pow_of_le_one (norm_nonneg _) small hi

end Submersion.Factorization.ScalarAux
