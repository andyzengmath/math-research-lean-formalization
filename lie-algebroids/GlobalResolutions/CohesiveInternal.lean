module

public import GlobalResolutions.CohesiveAugmentation
public import GlobalResolutions.CohesiveMap

/-!
# The internal differential of a cohesive module

Let `𝓑` be a commutative dg algebra without elements of negative degree, and let `f` be an
isomorphism from `A` to the part of degree zero of `𝓑`, as for the Chevalley–Eilenberg algebra of a
Lie algebroid. Let `B^{>0}` be the span of the elements of positive degree, and let `ε : B → A` be
the augmentation, whose kernel is `B^{>0}`.

* `GradedProjective.reduce` is the map `V ⊗_A B → V` with `x ⊗ b ↦ ε b • x`. Its kernel is
  `V ⊗ B^{>0}` (`GradedProjective.reduce_eq_zero_iff`).
* `CohesiveModule.internal` is the internal differential `D^[0]` of a cohesive module `(V, D)`: the
  unique `A`-linear map `V → V` such that `D (x ⊗ 1) - D^[0] x ⊗ 1` belongs to `V ⊗ B^{>0}` for all
  `x` (`CohesiveModule.existsUnique_internal`). It has degree one and square zero.
* The extension of scalars preserves the internal differential (`CohesiveModule.map_internal`).
-/

@[expose] public section

noncomputable section

open HolFol GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions

universe u v₁ v₂ w

variable {A : Type u} [CommRing A] [Algebra ℝ A] {B : Type v₁} [Ring B] [Algebra ℝ B]
  {B' : Type v₂} [Ring B'] [Algebra ℝ B'] {𝓑 : Cdga ℝ B} {𝓑' : Cdga ℝ B'} {f : 𝓑.Functions A}
  {f' : 𝓑'.Functions A} (hf : f.IsConnected) (hf' : f'.IsConnected)

/-! ### Reduction modulo positive degree -/

namespace GradedProjective

variable (V : GradedProjective.{u, w} A)

variable (f) in
/-- The subspace `V ⊗ B^{>0}` is the span of the elements `x ⊗ b` such that `b` is homogeneous of
positive degree. -/
theorem tensorSpan_positive : V.tensorSpan f 𝓑.positive = Submodule.span ℝ
    {z | ∃ (x : V) (n : ℤ) (b : B), 0 < n ∧ b ∈ 𝓑.gr n ∧ z = V.tmul f x b} := by
  apply le_antisymm
  · refine tensorSpan_le.2 fun x => Cdga.positive_le (S := (Submodule.span ℝ _).comap
      (V.tmul f x)).2 fun n hn b hb => Submodule.subset_span ⟨x, n, b, hn, hb, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro z ⟨x, n, b, hn, hb, rfl⟩
    exact tmul_mem_tensorSpan x (Cdga.mem_positive hn hb)

/-- The map `V ⊗_A B → V` with `x ⊗ b ↦ ε b • x`, where `ε b` is the component of degree zero
of `b`. -/
def reduce : V.Tensor f →ₗ[ℝ] V :=
  lift V.right f.scalarMap
    (((LinearMap.lsmul A V).restrictScalars₁₂ ℝ ℝ).flip.compl₂ hf.augmentation.toLinearMap)
    fun x a b => by
      change hf.augmentation b • a • x = hf.augmentation (f.toAlgHom a * b) • x
      rw [map_mul hf.augmentation, hf.augmentation_functions, smul_smul, mul_comm]

theorem reduce_tmul (x : V) (b : B) : V.reduce hf (V.tmul f x b) = hf.augmentation b • x := rfl

theorem reduce_tmul_one (x : V) : V.reduce hf (V.tmul f x 1) = x := by
  rw [reduce_tmul, map_one hf.augmentation, one_smul]

theorem reduce_act (z : V.Tensor f) (b : B) :
    V.reduce hf ((V.tensor f).act z b) = hf.augmentation b • V.reduce hf z := by
  induction z using tensor_induction with
  | tmul i j x c _ _ =>
    rw [act_tmul, reduce_tmul, reduce_tmul, map_mul hf.augmentation, smul_smul, mul_comm]
  | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, hu, hv, map_add, smul_add]

variable {V} in
theorem reduce_mem {i : ℤ} {z : V.Tensor f} (hz : z ∈ (V.tensor f).grade.part i) :
    V.reduce hf z ∈ V.grade.part i := by
  refine grade_induction V.right f.scalarMap hz (fun j k x b hx hb h => ?_) fun u v hu hv => ?_
  · change V.reduce hf (V.tmul f x b) ∈ _
    rw [reduce_tmul]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [← h, add_zero]
      exact V.smul_mem hx _
    · rw [hf.augmentation_of_mem hk hb, zero_smul]
      exact zero_mem _
  · rw [map_add]
    exact add_mem hu hv

/-- An element `z` of `V ⊗_A B` differs from `reduce z ⊗ 1` by an element of `V ⊗ B^{>0}`. -/
theorem sub_reduce_mem (z : V.Tensor f) :
    z - V.tmul f (V.reduce hf z) 1 ∈ V.tensorSpan f 𝓑.positive := by
  induction z using tensor_induction with
  | tmul i j x b _ _ =>
    rw [reduce_tmul, smul_tmul, mul_one, ← map_sub]
    exact tmul_mem_tensorSpan x (hf.sub_augmentation_mem b)
  | add u v hu hv =>
    rw [map_add, map_add, LinearMap.add_apply, add_sub_add_comm]
    exact add_mem hu hv

variable {V} in
/-- The kernel of the reduction is the span `V ⊗ B^{>0}` of the elements `x ⊗ b` with `b` of
positive degree. -/
theorem reduce_eq_zero_iff {z : V.Tensor f} :
    V.reduce hf z = 0 ↔ z ∈ V.tensorSpan f 𝓑.positive := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hz := V.sub_reduce_mem hf z
    rwa [h, map_zero, LinearMap.zero_apply, sub_zero] at hz
  · refine (tensorSpan_le (T := LinearMap.ker (V.reduce hf))).2 (fun x b hb => ?_) h
    rw [LinearMap.mem_ker, reduce_tmul, hf.augmentation_of_mem_positive hb, zero_smul]

/-- The reduction is compatible with the extension of scalars. -/
theorem reduce_push (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f') (z : V.Tensor f) :
    V.reduce hf' (V.push φ hφ z) = V.reduce hf z := by
  induction z using tensor_induction with
  | tmul i j x b _ _ =>
    rw [push_tmul, reduce_tmul, reduce_tmul, hf.augmentation_map hf' hφ]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]

end GradedProjective

/-! ### The internal differential -/

namespace CohesiveModule

open GradedProjective

variable (E : CohesiveModule.{u, v₁, w} f)

/-- The internal differential `D^[0]` of a cohesive module `(V, D)`: the part of `D` on `V` without
forms of positive degree. It sends `x` to the reduction of `D (x ⊗ 1)`. -/
def internal : E.carrier →ₗ[A] E.carrier where
  toFun x := E.reduce hf (E.D (E.tmul f x 1))
  map_add' x y := by rw [map_add, LinearMap.add_apply, map_add, map_add]
  map_smul' a x := by
    induction x using E.grade.induction with
    | add x y hx hy =>
      rw [smul_add, map_add, LinearMap.add_apply, map_add, map_add, hx, hy, map_add,
        LinearMap.add_apply, map_add, map_add, smul_add]
    | hom i x hx =>
      rw [smul_tmul, mul_one, E.D_tmul hx, map_add, reduce_act, hf.augmentation_functions,
        map_zsmul, reduce_tmul, hf.augmentation_d, zero_smul, smul_zero, add_zero]
      rfl

theorem internal_apply (x : E.carrier) : E.internal hf x = E.reduce hf (E.D (E.tmul f x 1)) := rfl

/-- The difference between `D (x ⊗ 1)` and `D^[0] x ⊗ 1` belongs to `V ⊗ B^{>0}`. -/
theorem D_sub_internal_mem (x : E.carrier) :
    E.D (E.tmul f x 1) - E.tmul f (E.internal hf x) 1 ∈ E.tensorSpan f 𝓑.positive :=
  E.sub_reduce_mem hf _

/-- The value `D^[0] x` is the only element `y` of `V` such that the difference between `D (x ⊗ 1)`
and `y ⊗ 1` belongs to `V ⊗ B^{>0}`. -/
theorem eq_internal {x y : E.carrier}
    (h : E.D (E.tmul f x 1) - E.tmul f y 1 ∈ E.tensorSpan f 𝓑.positive) : y = E.internal hf x := by
  have h' := (reduce_eq_zero_iff hf).2 h
  rw [map_sub, reduce_tmul_one, sub_eq_zero] at h'
  exact h'.symm

include hf in
/-- There is a unique `A`-linear map `δ : V → V` such that `D (x ⊗ 1) - δ x ⊗ 1` belongs to
`V ⊗ B^{>0}` for all `x`. It is the internal differential. -/
theorem existsUnique_internal : ∃! δ : E.carrier →ₗ[A] E.carrier, ∀ x,
    E.D (E.tmul f x 1) - E.tmul f (δ x) 1 ∈ E.tensorSpan f 𝓑.positive :=
  ⟨E.internal hf, E.D_sub_internal_mem hf, fun _ h => LinearMap.ext fun x => E.eq_internal hf (h x)⟩

/-- The internal differential has degree one. -/
theorem internal_mem {i : ℤ} {x : E.carrier} (hx : x ∈ E.grade.part i) :
    E.internal hf x ∈ E.grade.part (i + 1) :=
  reduce_mem hf (E.D_mem (tmul_one_mem f hx))

/-- The reduction is a chain map from `(V ⊗_A B, D)` to `V` with the internal differential. -/
theorem reduce_D (z : E.Tensor f) : E.reduce hf (E.D z) = E.internal hf (E.reduce hf z) := by
  induction z using tensor_induction with
  | tmul i j x b hx _ =>
    rw [E.D_tmul hx, map_add, reduce_act, map_zsmul, reduce_tmul, hf.augmentation_d, zero_smul,
      smul_zero, add_zero, reduce_tmul, map_smul, internal_apply]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

/-- The square of the internal differential is zero. -/
theorem internal_internal (x : E.carrier) : E.internal hf (E.internal hf x) = 0 := by
  rw [E.internal_apply hf x, ← reduce_D, E.D_D, map_zero]

/-- The extension of scalars preserves the internal differential. -/
theorem map_internal (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f') :
    (E.map φ hφ).internal hf' = E.internal hf := by
  apply LinearMap.ext
  intro x
  rw [internal_apply, map_D_tmul_one, reduce_push hf hf', internal_apply]

end CohesiveModule

end GlobalResolutions
