module

public import HomDescent.SmoothTensor
public import HomDescent.SmoothGenerators
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# The universal property of the smooth tensor

For each continuous seminorm on the target, joint continuity gives a bound
at one coefficient level. Maximality of the projective seminorm gives the
corresponding bound on algebraic tensors. This allows extension to the
completion for any complete Hausdorff target defined by complex seminorms.
-/

@[expose] public section

noncomputable section
open scoped NNReal TensorProduct

namespace HomDescent

/-- Give the target the seminorm `q` alone. The operator norm of the curried
map is then a continuous seminorm on the coefficient space. -/
private theorem bilinear_bound {S C Y : Type*}
    [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [AddCommGroup Y] [Module ℂ Y]
    {p : SeminormFamily ℂ S ℕ} (hp : WithSeminorms p) (hm : Monotone p)
    (f : S →ₗ[ℂ] C →ₗ[ℂ] Y) (q : Seminorm ℂ Y)
    (hc : ∀ z : S × C, Continuous fun t : S × C ↦ q (f t.1 t.2 - f z.1 z.2)) :
    ∃ n : ℕ, ∃ K : ℝ≥0, 0 < (K : ℝ) ∧
      ∀ x c, q (f x c) ≤ (K : ℝ) * p n x * ‖c‖ := by
  let _ := hp.isTopologicalAddGroup
  let _ := hp.continuousSMul
  let _ : SeminormedAddCommGroup Y := q.toSeminormedAddCommGroup
  let _ : NormedSpace ℂ Y := { norm_smul_le := fun z x ↦ (map_smul_eq_mul q z x).le }
  have hf : Continuous (fun z : S × C ↦ f z.1 z.2) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    exact (hc z).tendsto' z 0 (by simp)
  let g := curryJoint f hf
  obtain ⟨s, K, hK, hg⟩ := Seminorm.bound_of_continuous hp
    ((normSeminorm ℂ (C →L[ℂ] Y)).comp g.toLinearMap) g.continuous.norm
  let n := s.sup id
  have hsup : s.sup p ≤ p n := Finset.sup_le fun i hi ↦ hm (Finset.le_sup (f := id) hi)
  refine ⟨n, K, lt_of_le_of_ne K.coe_nonneg (NNReal.coe_ne_zero.mpr hK).symm, ?_⟩
  intro x c
  have bound : ‖g x‖ ≤ (K : ℝ) * p n x :=
    (hg x).trans (mul_le_mul_of_nonneg_left (hsup x) K.coe_nonneg)
  exact (g x).le_of_opNorm_le bound c

/-- Extend a linear map from a dense image with its induced uniformity.
The seminorm bounds also ensure that the map kills the kernel of `j`. -/
private theorem extend_dense {V M Y : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M] [UniformSpace M] [IsUniformAddGroup M]
    [ContinuousConstSMul ℂ M] [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y]
    [IsUniformAddGroup Y] [T2Space Y] [CompleteSpace Y] [PolynormableSpace ℂ Y]
    (j : V →ₗ[ℂ] M) (hd : DenseRange j) (f : V →ₗ[ℂ] Y)
    (bound : ∀ q : Seminorm ℂ Y, Continuous q →
      ∃ p : Seminorm ℂ M, Continuous p ∧ q.comp f ≤ p.comp j) :
    ∃ T : M →L[ℂ] Y, ∀ x, T (j x) = f x := by
  let _ : UniformSpace V := UniformSpace.comap j inferInstance
  have hu : IsUniformInducing j := ⟨rfl⟩
  let _ : IsUniformAddGroup V := IsUniformInducing.isUniformAddGroup j hu
  let e : V →L[ℂ] M := ⟨j, hu.uniformContinuous.continuous⟩
  have hc : Continuous f := by
    apply (PolynormableSpace.withSeminorms ℂ Y).continuous_of_continuous_comp f
    rintro ⟨q, hq⟩
    obtain ⟨p, hp, hle⟩ := bound q hq
    have h : Continuous (p.comp j) := hp.comp e.continuous
    exact Seminorm.continuous_of_le h hle
  let F : V →L[ℂ] Y := ⟨f, hc⟩
  exact ⟨F.extend e, fun x ↦ F.extend_eq (e := e) hd hu x⟩

namespace Shifted.DefiningProjections

universe ui ub uc ue us

section Extension

variable {A : Shifted.{ui,ub,uc,ue,max us uc}} {i : A.I}
  {S : Type us} [AddCommGroup S] [Module ℂ S] [TopologicalSpace S]
  {p : ∀ r, S →ₗ[ℂ] A.E i r} (h : A.DefiningProjections i p)

include h

/-- Control a finite sum of elementary tensors by one projected tensor norm. -/
theorem lift_bound {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] (f : S →ₗ[ℂ] A.C i →ₗ[ℂ] Y)
    (hf : Continuous fun z : S × A.C i ↦ f z.1 z.2)
    (q : Seminorm ℂ Y) (hq : Continuous q) :
    ∃ n : ℕ, ∃ K : ℝ≥0, q.comp (TensorProduct.lift f) ≤
      K • (A.tensor i (A.index i n)).projectedSeminorm (p (A.index i n)) := by
  obtain ⟨n, K, hK, bound⟩ := bilinear_bound h.topology h.monotone f q
    (fun z ↦ hq.comp (hf.sub (continuous_const (y := f z.1 z.2))))
  have hn : n ≤ A.index i n := Nat.le_add_left n _
  let P := A.tensor i (A.index i n)
  let test := K⁻¹ • q.comp (TensorProduct.lift f)
  have le : test ≤ P.projectedSeminorm (p (A.index i n)) := by
    apply (Projective.projective_isGreatest (p (A.index i n)) P (h.dense _)).2
    intro x c
    change ((K⁻¹ : ℝ≥0) : ℝ) * q (f x c) ≤ ‖p (A.index i n) x‖ * ‖c‖
    rw [NNReal.coe_inv, inv_mul_le_iff₀ hK, ← mul_assoc]
    exact (bound x c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.monotone hn x) hK.le) (norm_nonneg c))
  refine ⟨n, K, fun t ↦ ?_⟩
  have ht := le t
  change ((K⁻¹ : ℝ≥0) : ℝ) * q (TensorProduct.lift f t) ≤ _ at ht
  rw [NNReal.coe_inv, inv_mul_le_iff₀ hK] at ht
  exact ht

/-- Every jointly continuous bilinear map extends uniquely to the smooth tensor. -/
theorem lift {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y]
    [IsUniformAddGroup Y] [T2Space Y] [CompleteSpace Y] [PolynormableSpace ℂ Y]
    (f : S →ₗ[ℂ] A.C i →ₗ[ℂ] Y) (hf : Continuous fun z : S × A.C i ↦ f z.1 z.2) :
    ∃! T : A.tensorCompletion i p →L[ℂ] Y, ∀ x c, T (A.tensorPure i p x c) = f x c := by
  let _ : IsUniformAddGroup (A.tensorCompletion i p) :=
    (A.tensorCompletion i p).toAddSubgroup.isUniformAddGroup
  have bound (q : Seminorm ℂ Y) (hq : Continuous q) :
      ∃ r : Seminorm ℂ (A.tensorCompletion i p), Continuous r ∧
        q.comp (TensorProduct.lift f) ≤ r.comp (A.includeTensor i p) := by
    obtain ⟨n, K, hk⟩ := h.lift_bound f hf q hq
    let r := (normSeminorm ℂ _).comp (A.tensorEval i p n).toLinearMap
    have hr : Continuous r := (A.tensorEval i p n).continuous.norm
    exact ⟨K • r, hr.const_smul K, hk⟩
  obtain ⟨T, ht⟩ := extend_dense (A.includeTensor i p) (A.includeTensor_dense i p)
    (TensorProduct.lift f) bound
  have pure (x c) : T (A.tensorPure i p x c) = f x c := ht (x ⊗ₜ[ℂ] c)
  refine ⟨T, pure, ?_⟩
  intro U hU
  apply ContinuousLinearMap.ext_on (A.tensorPure_dense i p)
  rintro _ ⟨⟨x, c⟩, rfl⟩
  exact (hU x c).trans (pure x c).symm

end Extension

/-- A free source with the regular action and closed span grading supplies
the smooth generator presentation. The tensor lift is derived above. -/
def generatorData {A : Shifted.{ui,ub,uc,ue,max us uc}} {i : A.I}
    {S : Type us} [Ring S] [Algebra ℂ S] [TopologicalSpace S]
    {p : ∀ r, S →ₗ[ℂ] A.E i r} (h : A.DefiningProjections i p)
    {D : Curved.Coefficients S}
    {N : Type*} [AddCommGroup N] [Module ℂ N] [UniformSpace N] [IsUniformAddGroup N]
    [T2Space N] [CompleteSpace N] [PolynormableSpace ℂ N]
    (X : Curved.Connection D (A.tensorCompletion i p)) (Y : Curved.Connection D N)
    (fiber : ℤ → Submodule ℂ (A.C i))
    (regular : ∀ a b c, X.act a (A.tensorPure i p b c) = A.tensorPure i p (a * b) c)
    (grades : ∀ r, X.grade r = (Submodule.span ℂ
      {z : A.tensorCompletion i p | ∃ q k : ℤ, q + k = r ∧ ∃ a ∈ D.grade q,
        ∃ c ∈ fiber k, z = A.tensorPure i p a c}).topologicalClosure)
    (closed : ∀ r, IsClosed (Y.grade r : Set N))
    (action : Continuous fun z : S × N ↦ Y.act z.1 z.2) :
    Curved.SmoothGeneratorData (A.C i) X Y where
  fiber := fiber
  tmul := A.tensorPure i p
  tmul_joint := h.joint
  dense := A.tensorPure_dense i p
  lift f hf := (h.lift f hf).exists
  regular := regular
  source_grade := grades
  target_closed := closed
  action_joint := action

end Shifted.DefiningProjections
end HomDescent
