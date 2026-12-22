module

public import HomDescent.Projective
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Construction of the completed projective tensor

The product bound controls every admissible seminorm on finite sums.
Their supremum gives the projective seminorm on the algebraic tensor.
-/

@[expose] public section

noncomputable section
open UniformSpace
open scoped NNReal TensorProduct

namespace HomDescent.Projective

universe u v

variable (E : Type u) (C : Type v)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup C] [NormedSpace ℂ C]

def tensorSeminorm : Seminorm ℂ (E ⊗[ℂ] C) :=
  sSup {p : Seminorm ℂ (E ⊗[ℂ] C) | ∀ x c, p (x ⊗ₜ[ℂ] c) ≤ ‖x‖ * ‖c‖}

theorem tensorSeminorm_isGreatest :
    IsGreatest {p : Seminorm ℂ (E ⊗[ℂ] C) | ∀ x c, p (x ⊗ₜ[ℂ] c) ≤ ‖x‖ * ‖c‖}
      (tensorSeminorm E C) := by
  let s := {p : Seminorm ℂ (E ⊗[ℂ] C) | ∀ x c, p (x ⊗ₜ[ℂ] c) ≤ ‖x‖ * ‖c‖}
  have pointwise (t : E ⊗[ℂ] C) : ∃ M : ℝ, ∀ p ∈ s, p t ≤ M := by
    induction t using TensorProduct.inductionOn with
    | tmul x c => exact ⟨‖x‖ * ‖c‖, fun _ hp ↦ hp x c⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, fun p hp ↦ (map_add_le_add p x y).trans (add_le_add (ha p hp) (hb p hp))⟩
  have bound : BddAbove s := by
    refine Seminorm.bddAbove_iff.mpr ⟨fun t ↦ (pointwise t).choose, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ t
    exact (pointwise t).choose_spec p hp
  have : Nonempty ↥s := ⟨⟨0, fun x c ↦ mul_nonneg (norm_nonneg x) (norm_nonneg c)⟩⟩
  refine ⟨?_, fun _ hp ↦ le_csSup bound hp⟩
  intro x c
  change (sSup s) (x ⊗ₜ[ℂ] c) ≤ _
  rw [Seminorm.sSup_apply bound]
  exact ciSup_le fun p ↦ p.property x c

/-- Normalize the pullback of the target norm before using maximality. -/
theorem tensorLift_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (f : E →L[ℂ] C →L[ℂ] Z) (hf : 0 < ‖f‖) (t : E ⊗[ℂ] C) :
    ‖TensorProduct.lift f.toLinearMap₁₂ t‖ ≤ ‖f‖ * tensorSeminorm E C t := by
  let k : ℝ≥0 := ⟨‖f‖⁻¹, (inv_pos.mpr hf).le⟩
  let q := k • (normSeminorm ℂ Z).comp (TensorProduct.lift f.toLinearMap₁₂)
  have le : q ≤ tensorSeminorm E C := by
    apply (tensorSeminorm_isGreatest E C).2
    intro x c
    change ‖f‖⁻¹ * ‖f x c‖ ≤ ‖x‖ * ‖c‖
    rw [inv_mul_le_iff₀ hf, ← mul_assoc]
    exact f.le_opNorm₂ x c
  exact (inv_mul_le_iff₀ hf).mp (le t)

/-- The separated Banach completion satisfies the projective universal property. -/
def completion : Projective.{u,v,max u v} E C := by
  let _ : SeminormedAddCommGroup (E ⊗[ℂ] C) := (tensorSeminorm E C).toSeminormedAddCommGroup
  let _ : NormedSpace ℂ (E ⊗[ℂ] C) :=
    { norm_smul_le := fun z t ↦ (map_smul_eq_mul (tensorSeminorm E C) z t).le }
  let j : E ⊗[ℂ] C →ₗ[ℂ] Completion (E ⊗[ℂ] C) := Completion.toComplₗᵢ.toLinearMap
  let T := (TensorProduct.mk ℂ E C).compr₂ j
  have bound (x : E) (c : C) : ‖T x c‖ ≤ ‖x‖ * ‖c‖ :=
    (Completion.norm_coe (x ⊗ₜ[ℂ] c)).trans_le ((tensorSeminorm_isGreatest E C).1 x c)
  refine {
    X := Completion (E ⊗[ℂ] C)
    tmul := T.mkContinuous₂ 1 (fun x c ↦ by rw [one_mul]; exact bound x c)
    pure_bound := bound
    dense := ?_
    extend := ?_ }
  · intro z
    refine closure_mono ?_ (Completion.denseRange_coe z)
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x c => exact Submodule.subset_span ⟨(x, c), rfl⟩
    | add x y hx hy =>
      rw [Completion.coe_add]
      exact Submodule.add_mem _ hx hy
  · intro Z _ _ _ f
    by_cases hf : f = 0
    · subst f
      refine ⟨0, fun _ _ ↦ rfl, ?_⟩
      rw [ContinuousLinearMap.opNorm_zero, ContinuousLinearMap.opNorm_zero]
    have pos : 0 < ‖f‖ := lt_of_le_of_ne f.opNorm_nonneg fun h ↦
      hf ((ContinuousLinearMap.opNorm_zero_iff f).mp h.symm)
    have h := tensorLift_le E C f pos
    let L := (TensorProduct.lift f.toLinearMap₁₂).mkContinuous ‖f‖ h
    let i : E ⊗[ℂ] C →L[ℂ] Completion (E ⊗[ℂ] C) :=
      Completion.toComplₗᵢ.toContinuousLinearMap
    let F := L.extend i
    have agree (t : E ⊗[ℂ] C) : F (t : Completion (E ⊗[ℂ] C)) = L t :=
      L.extend_eq (e := i) Completion.denseRange_coe (Completion.isUniformInducing_coe _) t
    refine ⟨F, fun x c ↦ agree (x ⊗ₜ[ℂ] c), F.opNorm_le_bound f.opNorm_nonneg ?_⟩
    intro z
    refine Completion.induction_on z
      (isClosed_le F.continuous.norm (continuous_const.mul continuous_norm)) ?_
    intro t
    rw [agree, Completion.norm_coe]
    exact h t

end HomDescent.Projective
