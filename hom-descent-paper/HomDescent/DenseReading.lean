module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Extension from a dense coefficient projection

A defining seminorm can have a kernel. A bound in the projected norms
makes a linear map descend through that kernel. For a bilinear map, extend
the second argument first and bound the operator norm before extending
the first argument.
-/

@[expose] public section

noncomputable section
open UniformSpace

namespace HomDescent

universe u v

/-- A linear projection with dense range in a Banach space. -/
structure DenseReading (A : Type u) [AddCommGroup A] [Module ℂ A] where
  E : Type u
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℂ E]
  [complete : CompleteSpace E]
  read : A →ₗ[ℂ] E
  dense : DenseRange read

attribute [instance] DenseReading.group DenseReading.space DenseReading.complete

namespace DenseReading

variable {A : Type u} [AddCommGroup A] [Module ℂ A]

/-- The separated completion for a single seminorm. -/
def ofSeminorm (p : Seminorm ℂ A) : DenseReading A := by
  let _ : SeminormedAddCommGroup A := p.toSeminormedAddCommGroup
  let _ : NormedSpace ℂ A := { norm_smul_le := fun z x ↦ (map_smul_eq_mul p z x).le }
  exact {
    E := Completion A
    read := Completion.toComplₗᵢ.toLinearMap
    dense := Completion.denseRange_coe }

theorem norm_read (p : Seminorm ℂ A) (x : A) : ‖(ofSeminorm p).read x‖ = p x := by
  let _ : SeminormedAddCommGroup A := p.toSeminormedAddCommGroup
  exact Completion.norm_coe x

variable (P : DenseReading A) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem ext_read {f g : P.E →L[ℂ] Y} (h : ∀ a, f (P.read a) = g (P.read a)) : f = g :=
  ContinuousLinearMap.ext (congrFun (P.dense.equalizer f.continuous g.continuous (funext h)))

variable [CompleteSpace Y]

theorem exists_extension (f : A →ₗ[ℂ] Y) (h : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖P.read x‖) :
    ∃ F : P.E →L[ℂ] Y, ∀ a, F (P.read a) = f a := by
  obtain ⟨C, hf⟩ := h
  let p := (normSeminorm ℂ P.E).comp P.read
  let _ : SeminormedAddCommGroup A := p.toSeminormedAddCommGroup
  let _ : NormedSpace ℂ A := { norm_smul_le := fun z x ↦ (map_smul_eq_mul p z x).le }
  let j : A →ₗᵢ[ℂ] P.E := ⟨P.read, fun _ ↦ rfl⟩
  let F := f.mkContinuous C hf
  exact ⟨F.extend j.toContinuousLinearMap, fun a ↦
    F.extend_eq (e := j.toContinuousLinearMap) P.dense j.isometry.isUniformInducing a⟩

/-- Extend an operator bounded in the projected norm. -/
def extend (f : A →ₗ[ℂ] Y) (h : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖P.read x‖) : P.E →L[ℂ] Y :=
  (P.exists_extension f h).choose

@[simp]
theorem extend_read (f : A →ₗ[ℂ] Y) (h : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖P.read x‖) (a : A) :
    P.extend f h (P.read a) = f a :=
  (P.exists_extension f h).choose_spec a

theorem norm_extend_le (f : A →ₗ[ℂ] Y) (h : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖P.read x‖)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C * ‖P.read x‖) :
    ‖P.extend f h‖ ≤ C := by
  refine (P.extend f h).opNorm_le_bound hc fun x ↦ ?_
  refine P.dense.induction_on x
    (isClosed_le (P.extend f h).continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro a
  rw [extend_read]
  exact hf a

variable {B : Type v} [AddCommGroup B] [Module ℂ B] (Q : DenseReading B)
  (f : A →ₗ[ℂ] B →ₗ[ℂ] Y)
  (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖P.read x‖ * ‖Q.read y‖)

include h in
theorem exists_bilinear :
    ∃ F : P.E →L[ℂ] Q.E →L[ℂ] Y, ∀ x y, F (P.read x) (Q.read y) = f x y := by
  obtain ⟨C, hc, hf⟩ := h
  have bound (x : A) : ∃ K : ℝ, ∀ y, ‖f x y‖ ≤ K * ‖Q.read y‖ :=
    ⟨C * ‖P.read x‖, hf x⟩
  let L : A →ₗ[ℂ] Q.E →L[ℂ] Y :=
    { toFun := fun x ↦ Q.extend (f x) (bound x)
      map_add' := by
        intro x z
        apply Q.ext_read
        intro y
        simp only [extend_read, add_apply, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c x
        apply Q.ext_read
        intro y
        simp only [extend_read, RingHom.id_apply, smul_apply, map_smul, LinearMap.smul_apply] }
  have hL (x : A) : ‖L x‖ ≤ C * ‖P.read x‖ :=
    Q.norm_extend_le (f x) (bound x) (mul_nonneg hc (norm_nonneg _)) (hf x)
  refine ⟨P.extend L ⟨C, hL⟩, fun x y ↦ ?_⟩
  rw [extend_read]
  exact Q.extend_read (f x) (bound x) y

/-- Extend both arguments using the same product bound. -/
def bilinear : P.E →L[ℂ] Q.E →L[ℂ] Y :=
  (P.exists_bilinear Q f h).choose

@[simp]
theorem bilinear_read (x : A) (y : B) :
    P.bilinear Q f h (P.read x) (Q.read y) = f x y :=
  (P.exists_bilinear Q f h).choose_spec x y

end DenseReading
end HomDescent
