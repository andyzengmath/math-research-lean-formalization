module

public import HolFol.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Base change of adapted resolutions

Let `φ : 𝓐 → 𝓐'` be a homomorphism of dg algebras over a homomorphism `A₀ → A₀'` of commutative
algebras. The base change of an adapted resolution is an adapted resolution if the augmented complex
stays exact after the tensor product with `A₀'`, for example if `A₀'` is flat over `A₀`. Together
with the base change of `L∞`-algebroids this shows that the base change of an enhanced adapted
resolution of a dg Lie algebroid is an enhanced adapted resolution. This is the algebraic form of
Lemma `lem:sheafification-global-adapted` and of a part of Corollary `cor:local-comparison`.

* `HolFol.IsBaseChange.shift`: base change and shift;
* `HolFol.IsBaseChange.of_extMap`, `HolFol.IsBaseChange.exists_extMap`: base change of modules of
  the form `A ⊗ V`;
* `HolFol.AdaptedResolution.exists_baseChange`: the base change of an adapted resolution;
* `HolFol.AdaptedResolution.exists_enhanced_baseChange`: the base change of an enhanced adapted
  resolution.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A A' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
variable {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {φ : CdgaHom 𝓐 𝓐'}
variable {E : Type*} [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]
variable {E' : Type*} [AddCommGroup E'] [Module k E'] [Module A' E'] [IsScalarTower k A' E']
variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
variable {L' : Type*} [AddCommGroup L'] [Module k L'] [Module A' L'] [IsScalarTower k A' L']

section Shift

variable (𝓐 𝓐') in
/-- The isomorphism `a' ⊗ x ↦ (-1) ^ |a'| a' ⊗ s x` from `A' ⊗ E` to `A' ⊗ E[1]`. -/
noncomputable def sgShift : A' ⊗[k] E →ₗ[k] A' ⊗[k] Shift 𝓐 E :=
  TensorProduct.map (sg 𝓐'.gr 1) (shift 𝓐 E).toLinearMap

omit [Module A E] [IsScalarTower k A E] in
theorem sgShift_tmul (a : A') (x : E) :
    sgShift 𝓐 𝓐' (a ⊗ₜ[k] x) = sg 𝓐'.gr 1 a ⊗ₜ shift 𝓐 E x := rfl

omit [Module A E] [IsScalarTower k A E] in
variable (𝓐 𝓐') in
theorem sgShift_surjective : Function.Surjective (sgShift (E := E) 𝓐 𝓐') :=
  TensorProduct.map_surjective (fun a ↦ ⟨_, 𝓐'.sg_one_sg_one a⟩) (shift 𝓐 E).surjective

omit [Module A E] [IsScalarTower k A E] in
/-- The isomorphism `HolFol.sgShift` exchanges the actions on `E'` and on `E'[1]`. -/
theorem actMap_sgShift (j : E →ₗ[k] E') (z : A' ⊗[k] E) :
    actMap A' (shiftLin 𝓐 𝓐' j) (sgShift 𝓐 𝓐' z) = shift 𝓐' E' (actMap A' j z) := by
  refine LinearMap.congr_fun (f := actMap A' (shiftLin 𝓐 𝓐' j) ∘ₗ sgShift 𝓐 𝓐')
    (g := (shift 𝓐' E').toLinearMap ∘ₗ actMap A' j) (TensorProduct.ext' fun a x ↦ ?_) z
  change sg 𝓐'.gr 1 a • shift 𝓐' E' (j x) = shift 𝓐' E' (a • j x)
  rw [smul_shift, 𝓐'.sg_one_sg_one]

omit [IsScalarTower k A E] in
/-- The shift of a base change is the base change of the shifted module. -/
theorem IsBaseChange.shift {𝓔 : DGModule 𝓐 E} {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'}
    (hj : IsBaseChange φ 𝓔.toGrModule 𝓔'.toGrModule j) :
    IsBaseChange φ 𝓔.shift.toGrModule 𝓔'.shift.toGrModule (shiftLin 𝓐 𝓐' j) := by
  refine ⟨hj.toIsSemilinear.shift, fun y ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (HolFol.shift 𝓐' E').surjective y
    obtain ⟨z, rfl⟩ := hj.surjective y
    exact ⟨sgShift 𝓐 𝓐' z, actMap_sgShift j z⟩
  · obtain ⟨z, rfl⟩ := sgShift_surjective 𝓐 𝓐' z
    rw [LinearMap.mem_ker, actMap_sgShift, map_eq_zero_iff _ (HolFol.shift 𝓐' E').injective] at hz
    refine (hj.ker_le.trans (Submodule.span_le.2 ?_) :
      _ ≤ (Submodule.span k _).comap (sgShift 𝓐 𝓐')) hz
    rintro _ ⟨a', a, x, rfl⟩
    refine Submodule.subset_span ⟨sg 𝓐'.gr 1 a', sg 𝓐.gr 1 a, HolFol.shift 𝓐 E x, ?_⟩
    rw [map_sub, sgShift_tmul, sgShift_tmul, 𝓐'.sg_mul, φ.map_sg, smul_shift, 𝓐.sg_one_sg_one]

end Shift

section Adapted

variable {A₀ A₀' : Type*} [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable [CommRing A₀'] [Algebra k A₀'] [Algebra A₀' A'] [IsScalarTower k A₀' A']
variable [Algebra A₀ A₀']
variable [Module A₀ E] [IsScalarTower A₀ A E] [Module A₀ L] [IsScalarTower A₀ A L]
variable [Module A₀' E'] [IsScalarTower A₀' A' E'] [Module A₀' L'] [IsScalarTower A₀' A' L']
variable {V L₀ : Type*} [AddCommGroup V] [Module A₀ V] [AddCommGroup L₀] [Module A₀ L₀]

/-- Two additive maps on a tensor product are equal if they agree on the elements `m ⊗ n`. -/
private theorem tensor_addHom_ext {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] {f g : M ⊗[R] N →+ P}
    (h : ∀ m n, f (m ⊗ₜ n) = g (m ⊗ₜ n)) : f = g := AddMonoidHom.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul m n => exact h m n
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

omit [IsScalarTower k A E] [Algebra k A₀] [IsScalarTower k A₀ A] [Algebra k A₀']
  [IsScalarTower k A₀' A'] in
/-- The map `a' ⊗ (r ⊗ v) ↦ [a' r ⊗ inc v]` to a quotient of `𝓐' ⊗ 𝓔` in which `a' φ(a) ⊗ x` and
`a' ⊗ a x` are equal. -/
private theorem exists_extMap_section
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    {N : Submodule k (A' ⊗[k] E)}
    (hN : ∀ a' a (x : E), (a' * φ.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x) ∈ N) (inc : V →ₗ[A₀] E) :
    ∃ σ : A' ⊗[A₀'] (A₀' ⊗[A₀] V) →+ (A' ⊗[k] E) ⧸ N, ∀ a' r v,
      σ (a' ⊗ₜ (r ⊗ₜ v)) = N.mkQ ((a' * algebraMap A₀' A' r) ⊗ₜ inc v) := by
  let T : A' →ₗ[k] E →ₗ[k] (A' ⊗[k] E) ⧸ N := (TensorProduct.mk k A' E).compr₂ N.mkQ
  have hT : ∀ a' a x, T (a' * φ.toAlgHom a) x = T a' (a • x) := fun a' a x ↦
    (Submodule.Quotient.eq N).2 (hN a' a x)
  let τ : A' → A₀' ⊗[A₀] V →+ (A' ⊗[k] E) ⧸ N := fun a' ↦ TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun r ↦ (T (a' * algebraMap A₀' A' r)).toAddMonoidHom.comp
      inc.toAddMonoidHom) fun r r' ↦ AddMonoidHom.ext fun v ↦ by
        change T _ (inc v) = T _ (inc v) + T _ (inc v)
        rw [map_add, mul_add, map_add, LinearMap.add_apply])
    fun s r v ↦ by
      change T (a' * algebraMap A₀' A' (s • r)) (inc v) = T (a' * algebraMap A₀' A' r) (inc (s • v))
      rw [map_smul inc, ← algebraMap_smul A s (inc v), ← hT, hφ, Algebra.smul_def, RingHom.map_mul,
        Algebra.commutes, mul_assoc]
  have hτ : ∀ a' r v, τ a' (r ⊗ₜ v) = T (a' * algebraMap A₀' A' r) (inc v) := fun _ _ _ ↦ rfl
  refine ⟨TensorProduct.liftAddHom (AddMonoidHom.mk' τ fun a b ↦ ?_) fun s a z ↦ ?_,
    fun _ _ _ ↦ rfl⟩
  · refine tensor_addHom_ext fun r v ↦ ?_
    rw [AddMonoidHom.add_apply, hτ, hτ, hτ, add_mul, map_add, LinearMap.add_apply]
  · change τ (s • a) z = τ a (s • z)
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, hz, hz', smul_add, map_add]
    | tmul r v =>
      rw [TensorProduct.smul_tmul', hτ, hτ, smul_eq_mul, RingHom.map_mul, Algebra.smul_def,
        Algebra.commutes, mul_assoc]

omit [Algebra k A₀] [IsScalarTower k A₀ A] [Algebra k A₀'] [IsScalarTower k A₀' A'] in
/-- The map `a' ⊗ a (inc v) ↦ a' φ(a) ⊗ (1 ⊗ v)` on `𝓐' ⊗ 𝓔`, if `𝓔 = A ⊗ V`. -/
private theorem exists_extMap_retraction
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    {inc : V →ₗ[A₀] E} (hinc : Function.Bijective (extMap (A := A) inc)) :
    ∃ τ : A' ⊗[k] E →+ A' ⊗[A₀'] (A₀' ⊗[A₀] V), ∀ a' a v,
      τ (a' ⊗ₜ (a • inc v)) = (a' * φ.toAlgHom a) ⊗ₜ (1 ⊗ₜ v) := by
  let e : A ⊗[A₀] V ≃ₗ[A₀] E := LinearEquiv.ofBijective (extMap inc) hinc
  have he : ∀ a v, e.symm (a • inc v) = a ⊗ₜ v := fun a v ↦ e.symm_apply_eq.2 rfl
  let B : A' → A ⊗[A₀] V →+ A' ⊗[A₀'] (A₀' ⊗[A₀] V) := fun a' ↦ TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk'
      (fun v ↦ (a' * φ.toAlgHom a) ⊗ₜ[A₀'] ((1 : A₀') ⊗ₜ[A₀] v)) fun v v' ↦ by
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
      fun a b ↦ AddMonoidHom.ext fun v ↦ by
        change (a' * φ.toAlgHom (a + b)) ⊗ₜ[A₀'] ((1 : A₀') ⊗ₜ[A₀] v) = _ ⊗ₜ _ + _ ⊗ₜ _
        rw [map_add, mul_add, TensorProduct.add_tmul])
    fun s a v ↦ by
      change (a' * φ.toAlgHom (s • a)) ⊗ₜ[A₀'] ((1 : A₀') ⊗ₜ[A₀] v) =
        (a' * φ.toAlgHom a) ⊗ₜ[A₀'] ((1 : A₀') ⊗ₜ[A₀] (s • v))
      rw [Algebra.smul_def, map_mul, hφ, ← mul_assoc, ← Algebra.commutes, mul_assoc,
        ← Algebra.smul_def, TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        ← TensorProduct.smul_tmul, algebraMap_smul]
  have hB : ∀ a' a v, B a' (a ⊗ₜ v) = (a' * φ.toAlgHom a) ⊗ₜ (1 ⊗ₜ v) := fun _ _ _ ↦ rfl
  let C : A' →+ E →+ A' ⊗[A₀'] (A₀' ⊗[A₀] V) := AddMonoidHom.mk'
    (fun a' ↦ (B a').comp e.symm.toAddMonoidHom) fun a b ↦ by
      have : B (a + b) = B a + B b := tensor_addHom_ext fun r v ↦ by
        rw [AddMonoidHom.add_apply, hB, hB, hB, add_mul, TensorProduct.add_tmul]
      rw [this]; rfl
  have hC : ∀ a' a v, C a' (a • inc v) = (a' * φ.toAlgHom a) ⊗ₜ (1 ⊗ₜ v) := fun a' a v ↦ by
    rw [← hB, ← he]; rfl
  refine ⟨TensorProduct.liftAddHom C fun s a x ↦ ?_, hC⟩
  obtain ⟨z, rfl⟩ := hinc.2 x
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', smul_add, map_add]
  | tmul b v =>
    rw [extMap_tmul, ← smul_assoc, hC, hC, map_smul, smul_mul_assoc, mul_smul_comm]

omit [IsScalarTower k A E] [Algebra k A₀] [IsScalarTower k A₀ A] [Algebra k A₀']
  [IsScalarTower k A₀' A'] in
/-- **A criterion for base change.** Let `𝓔` be generated over `A` by the image of `inc : V → 𝓔`,
and let the elements `r • j (inc v)` identify `𝓔'` with `A' ⊗ (A₀' ⊗ V)`. Then `𝓔'` is the base
change of `𝓔`. -/
theorem IsBaseChange.of_extMap
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    {𝓔 : GrModule 𝓐 E} {𝓔' : GrModule 𝓐' E'} {j : E →ₗ[k] E'} (hj : IsSemilinear φ 𝓔 𝓔' j)
    {inc : V →ₗ[A₀] E} (hinc : Function.Surjective (extMap (A := A) inc))
    {inc' : A₀' ⊗[A₀] V →ₗ[A₀'] E'} (h : ∀ r v, inc' (r ⊗ₜ v) = r • j (inc v))
    (hinc' : Function.Bijective (extMap (A := A') inc')) : IsBaseChange φ 𝓔 𝓔' j := by
  refine { hj with surjective := fun y ↦ ?_, ker_le := fun z hz ↦ ?_ }
  · obtain ⟨w, rfl⟩ := hinc'.2 y
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      obtain ⟨z, hz⟩ := hw
      obtain ⟨z', hz'⟩ := hw'
      exact ⟨z + z', by rw [map_add, map_add, hz, hz']⟩
    | tmul a u =>
      rw [extMap_tmul]
      induction u using TensorProduct.inductionOn with
      | add u u' hu hu' =>
        obtain ⟨z, hz⟩ := hu
        obtain ⟨z', hz'⟩ := hu'
        exact ⟨z + z', by rw [map_add, map_add, hz, hz', smul_add]⟩
      | tmul r v => exact ⟨(r • a) ⊗ₜ inc v, by
          rw [extMap_tmul, h, smul_assoc, smul_comm]⟩
  · obtain ⟨σ, hσ⟩ := exists_extMap_section (N := Submodule.span k
      {z | ∃ a' a x, z = (a' * φ.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)}) hφ
        (fun a' a x ↦ Submodule.subset_span ⟨a', a, x, rfl⟩) inc
    have key : ∀ z : A' ⊗[k] E, ∃ w, σ w = Submodule.mkQ _ z ∧
        extMap (A := A') inc' w = actMap A' j z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' =>
        obtain ⟨w, h₁, h₂⟩ := hz
        obtain ⟨w', h₁', h₂'⟩ := hz'
        exact ⟨w + w', by rw [map_add, map_add, h₁, h₁'], by rw [map_add, map_add, h₂, h₂']⟩
      | tmul a' x =>
        obtain ⟨u, rfl⟩ := hinc x
        induction u using TensorProduct.inductionOn with
        | add u u' hu hu' =>
          obtain ⟨w, h₁, h₂⟩ := hu
          obtain ⟨w', h₁', h₂'⟩ := hu'
          refine ⟨w + w', ?_, ?_⟩
          · rw [map_add σ, map_add (extMap inc), TensorProduct.tmul_add, map_add, h₁, h₁']
          · rw [map_add (extMap inc'), map_add (extMap inc), TensorProduct.tmul_add, map_add,
              h₂, h₂']
        | tmul a v =>
          refine ⟨(a' * φ.toAlgHom a) ⊗ₜ (1 ⊗ₜ v), ?_, ?_⟩
          · rw [hσ, map_one, mul_one]
            exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨a', a, inc v, rfl⟩)
          · rw [extMap_tmul, extMap_tmul, extMap_tmul, h, one_smul, hj.map_smul, mul_smul]
    obtain ⟨w, h₁, h₂⟩ := key z
    rw [LinearMap.mem_ker.1 hz, ← map_zero (extMap (A := A') inc')] at h₂
    rw [hinc'.1 h₂, map_zero] at h₁
    exact (Submodule.Quotient.mk_eq_zero _).1 h₁.symm

omit [Algebra k A₀] [IsScalarTower k A₀ A] [Algebra k A₀'] [IsScalarTower k A₀' A'] in
/-- If `𝓔 = A ⊗ V` and `𝓔'` is the base change of `𝓔`, then `𝓔' = A' ⊗ (A₀' ⊗ V)`. -/
theorem IsBaseChange.exists_extMap
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    {𝓔 : GrModule 𝓐 E} {𝓔' : GrModule 𝓐' E'} {j : E →ₗ[k] E'} (hj : IsBaseChange φ 𝓔 𝓔' j)
    {inc : V →ₗ[A₀] E} (hinc : Function.Bijective (extMap (A := A) inc)) :
    ∃ inc' : A₀' ⊗[A₀] V →ₗ[A₀'] E', (∀ r v, inc' (r ⊗ₜ v) = r • j (inc v)) ∧
      Function.Bijective (extMap (A := A') inc') := by
  -- the map `r ⊗ v ↦ r j (inc v)`
  let _ : Module A₀ E' := Module.compHom E' (algebraMap A₀ A₀')
  have : IsScalarTower A₀ A₀' E' := ⟨fun s r y ↦ by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let l : V →ₗ[A₀] E' :=
    { toFun := fun v ↦ j (inc v)
      map_add' := fun v v' ↦ by rw [map_add, map_add]
      map_smul' := fun s v ↦ by
        rw [map_smul, ← algebraMap_smul A s (inc v), hj.map_smul, hφ, algebraMap_smul]; rfl }
  have hl : ∀ r v, l.liftBaseChange A₀' (r ⊗ₜ v) = r • j (inc v) := fun _ _ ↦ rfl
  refine ⟨l.liftBaseChange A₀', hl, ?_⟩
  generalize l.liftBaseChange A₀' = inc' at hl
  -- the inverse map
  obtain ⟨τ, hτ⟩ := exists_extMap_retraction (V := V) hφ hinc
  have hτ₀ : ∀ z ∈ LinearMap.ker (actMap A' j), τ z = 0 := fun z hz ↦ by
    suffices ∀ c : k, τ (c • z) = 0 by simpa using this 1
    have hz' := hj.ker_le hz
    clear hz
    induction hz' using Submodule.span_induction with
    | zero => intro c; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => intro c'; rw [← mul_smul]; exact hx _
    | mem x hx =>
      obtain ⟨a', a, x, rfl⟩ := hx
      intro c
      obtain ⟨u, rfl⟩ := hinc.2 x
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_sub, sub_eq_zero]
      induction u using TensorProduct.inductionOn with
      | add u u' hu hu' =>
        rw [map_add, smul_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add,
          hu, hu']
      | tmul b v =>
        rw [extMap_tmul, ← mul_smul, hτ, hτ, map_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
  have hτ₁ : ∀ w, ∃ z, actMap A' j z = extMap (A := A') inc' w ∧ τ z = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      obtain ⟨z, h₁, h₂⟩ := hw
      obtain ⟨z', h₁', h₂'⟩ := hw'
      exact ⟨z + z', by rw [map_add, map_add, h₁, h₁'], by rw [map_add, h₂, h₂']⟩
    | tmul a u =>
      induction u using TensorProduct.inductionOn with
      | add u u' hu hu' =>
        obtain ⟨z, h₁, h₂⟩ := hu
        obtain ⟨z', h₁', h₂'⟩ := hu'
        exact ⟨z + z', by rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₁'],
          by rw [TensorProduct.tmul_add, map_add, h₂, h₂']⟩
      | tmul r v =>
        refine ⟨(r • a) ⊗ₜ inc v, ?_, ?_⟩
        · rw [extMap_tmul, extMap_tmul, hl, smul_assoc, smul_comm]
        · have := hτ (r • a) 1 v
          rw [one_smul, map_one, mul_one] at this
          rw [this, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, h₁, rfl⟩ := hτ₁ w
    exact hτ₀ z (h₁.trans hw)
  · obtain ⟨z, rfl⟩ := hj.surjective y
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' =>
      obtain ⟨w, hw⟩ := hz
      obtain ⟨w', hw'⟩ := hz'
      exact ⟨w + w', by rw [map_add, map_add, hw, hw']⟩
    | tmul a' x =>
      obtain ⟨u, rfl⟩ := hinc.2 x
      induction u using TensorProduct.inductionOn with
      | add u u' hu hu' =>
        obtain ⟨w, hw⟩ := hu
        obtain ⟨w', hw'⟩ := hu'
        refine ⟨w + w', ?_⟩
        rw [map_add (extMap inc'), map_add (extMap inc), TensorProduct.tmul_add, map_add, hw, hw']
      | tmul a v => exact ⟨(a' * φ.toAlgHom a) ⊗ₜ (1 ⊗ₜ v), by
          rw [extMap_tmul, extMap_tmul, extMap_tmul, hl, one_smul, hj.map_smul, mul_smul]⟩

section BaseChangeGrading

variable {X Y : Type*} [AddCommGroup X] [Module A₀ X] [AddCommGroup Y] [Module A₀' Y]

/-- A linear map from `A₀' ⊗ X` maps the extension of `U` to `P` if it does so for the elements
`1 ⊗ u`. -/
private theorem apply_mem_of_mem_baseChange {U : Submodule A₀ X} {P : Submodule A₀' Y}
    {f : A₀' ⊗[A₀] X →ₗ[A₀'] Y} (h : ∀ u ∈ U, f (1 ⊗ₜ u) ∈ P) {z : A₀' ⊗[A₀] X}
    (hz : z ∈ U.baseChange A₀') : f z ∈ P := by
  rw [Submodule.baseChange_eq_span] at hz
  refine (Submodule.span_le (p := P.comap f)).2 ?_ hz
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- The extension of scalars of the homogeneous parts of a graded projective module. -/
private theorem projective_baseChange (𝒳 : ℤ → Submodule A₀ X) [Decomposition 𝒳] (i : ℤ)
    [Module.Projective A₀ (𝒳 i)] : Module.Projective A₀' ((𝒳 i).baseChange A₀') :=
  .of_equiv (LinearEquiv.ofBijective _ (toBaseChange_bijective (S := A₀') 𝒳 i))

/-- If a homogeneous element is in the image of a homogeneous map, then it is the image of a
homogeneous element. -/
private theorem exists_homogeneous_eq {𝒴 : ℤ → Submodule A₀' Y} [Decomposition 𝒴] {d : Y →ₗ[A₀'] Y}
    (hd : ∀ i, ∀ y ∈ 𝒴 i, d y ∈ 𝒴 (i + 1)) {i : ℤ} {y : Y} (hy : y ∈ 𝒴 i) (h : ∃ u, d u = y) :
    ∃ u ∈ 𝒴 (i - 1), d u = y := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨degCut 𝒴 (· = i - 1) u, degCut_mem _ _, ?_⟩
  rw [map_degCut_eq hd, sub_add_cancel, degCut_self hy]

end BaseChangeGrading

/-- If `𝓔 = A ⊗ V`, then a linear map `p₀ : V → L₀` over `A₀` extends to a linear map over `A`. -/
theorem exists_extMap_hom {inc : V →ₗ[A₀] E} (hinc : Function.Bijective (extMap (A := A) inc))
    (incL : L₀ →ₗ[A₀] L) (p₀ : V →ₗ[A₀] L₀) :
    ∃ p : E →ₗ[A] L, ∀ v, p (inc v) = incL (p₀ v) := by
  let e : A ⊗[A₀] V ≃ₗ[A₀] E := LinearEquiv.ofBijective (extMap inc) hinc
  have he : ∀ z, e.symm (extMap inc z) = z := e.symm_apply_apply
  refine ⟨
    { toFun := fun x ↦ extMap incL (p₀.baseChange A (e.symm x))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun a x ↦ ?_ }, fun v ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hinc.2 x
    rw [← extMap_smul, he, he, map_smul, extMap_smul, RingHom.id_apply]
  · change extMap incL (p₀.baseChange A (e.symm (inc v))) = _
    have : inc v = extMap (A := A) inc (1 ⊗ₜ v) := by rw [extMap_tmul, one_smul]
    rw [this, he, LinearMap.baseChange_tmul, extMap_tmul, one_smul]

/-- The homogeneous parts of `𝓔'` as submodules over `A₀'`. -/
def Cdga.IsFormAlgebra.grBase (h' : 𝓐'.IsFormAlgebra A₀') (𝓔' : GrModule 𝓐' E') (i : ℤ) :
    Submodule A₀' E' where
  carrier := 𝓔'.gr i
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r x hx := by
    have := 𝓔'.smul_mem (h'.algebraMap_mem r) hx
    rwa [zero_add, algebraMap_smul] at this

omit [IsScalarTower k A E] [IsScalarTower k A L] in
/-- The base change of a map which commutes with the differentials commutes with them. -/
theorem IsBaseChange.comp_d {𝓔 : DGModule 𝓐 E} {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'}
    (hj : IsBaseChange φ 𝓔.toGrModule 𝓔'.toGrModule j) (hjd : ∀ x, j (𝓔.d x) = 𝓔'.d (j x))
    {𝓛 : DGModule 𝓐 L} {𝓛' : DGModule 𝓐' L'} {i : L →ₗ[k] L'} (hid : ∀ x, i (𝓛.d x) = 𝓛'.d (i x))
    {p : E →ₗ[A] L} (hp : ∀ x, p (𝓔.d x) = 𝓛.d (p x)) {p' : E' →ₗ[A'] L'}
    (h : ∀ x, p' (j x) = i (p x)) (y : E') : p' (𝓔'.d y) = 𝓛'.d (p' y) := by
  induction y using hj.induction_smul with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul l a ha x =>
    have hs : ∀ y, p' (l.negOnePow • y) = l.negOnePow • p' y :=
      map_units_smul (p'.restrictScalars k) _
    rw [𝓔'.d_smul ha, map_add, map_smul, hs, map_smul, map_smul, ← hjd, h, h, hp, hid,
      𝓛'.d_smul ha]

omit [IsScalarTower k A E] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A] [Algebra k A₀']
  [IsScalarTower k A₀' A'] [IsScalarTower A₀ A E] in
/-- The differential of `𝓔'` is the base change of `d₀` up to terms of positive form degree. -/
private theorem d_extMap_sub_mem (h' : 𝓐'.IsFormAlgebra A₀') {𝓔 : DGModule 𝓐 E}
    {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'} (hj : IsSemilinear φ 𝓔.toGrModule 𝓔'.toGrModule j)
    (hjd : ∀ x, j (𝓔.d x) = 𝓔'.d (j x)) {inc : V →ₗ[A₀] E} {inc' : A₀' ⊗[A₀] V →ₗ[A₀'] E'}
    (hinc : ∀ r v, inc' (r ⊗ₜ v) = r • j (inc v)) {d₀ : V →ₗ[A₀] V}
    (hd : ∀ v, 𝓔.d (inc v) - inc (d₀ v) ∈ 𝓐.posPart E) (z : A₀' ⊗[A₀] V) :
    𝓔'.d (inc' z) - inc' (d₀.baseChange A₀' z) ∈ 𝓐'.posPart E' := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem hz hz'
  | tmul r v =>
    have key : 𝓐.posPart E ≤ (𝓐'.posPart E').comap
        (Algebra.lsmul k k E' (algebraMap A₀' A' r) ∘ₗ j) := Cdga.posPart_le fun i hi a ha x ↦ by
      have := Cdga.smul_mem_posPart (by omega)
        (SetLike.mul_mem_graded (h'.algebraMap_mem r) (φ.map_mem ha)) (j x)
      rwa [mul_smul, ← hj.map_smul] at this
    have h₁ : algebraMap A₀' A' r • j (𝓔.d (inc v) - inc (d₀ v)) ∈ 𝓐'.posPart E' := key (hd v)
    have h₂ : 𝓐'.d (algebraMap A₀' A' r) • j (inc v) ∈ 𝓐'.posPart E' :=
      Cdga.smul_mem_posPart (by omega) (𝓐'.d_mem (h'.algebraMap_mem r)) _
    rw [LinearMap.baseChange_tmul, hinc, hinc, ← algebraMap_smul A' r (j (inc v)),
      ← algebraMap_smul A' r (j (inc (d₀ v))), 𝓔'.d_smul (h'.algebraMap_mem r), Int.negOnePow_zero,
      one_smul, ← hjd, add_sub_assoc, ← smul_sub, ← map_sub]
    exact add_mem h₂ h₁

/-- An element of `A₀' ⊗ V` in the kernels of `1 ⊗ d₀` and of `1 ⊗ p₀` is in the image of `1 ⊗ d₀`,
if the extension of the augmented complex is exact. -/
private theorem exists_baseChange_eq {d₀ : V →ₗ[A₀] V} {p₀ : V →ₗ[A₀] L₀}
    (h : Function.Exact (d₀.lTensor A₀') ((d₀.prod p₀).lTensor A₀')) {z : A₀' ⊗[A₀] V}
    (h₁ : d₀.baseChange A₀' z = 0) (h₂ : p₀.baseChange A₀' z = 0) :
    ∃ u, d₀.baseChange A₀' u = z := by
  refine (h z).1 ?_
  have e : d₀.prod p₀ = LinearMap.inl A₀ V L₀ ∘ₗ d₀ + LinearMap.inr A₀ V L₀ ∘ₗ p₀ := by
    ext v <;> simp
  rw [LinearMap.baseChange_eq_lTensor] at h₁ h₂
  rw [e, LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp_apply,
    LinearMap.lTensor_comp_apply, h₁, h₂, map_zero, map_zero, add_zero]

omit [Algebra k A₀] [IsScalarTower k A₀ A] [Algebra k A₀'] [IsScalarTower k A₀' A'] in
/-- **Base change of adapted resolutions.** Let `R` be an adapted resolution `p : 𝓔 → 𝓛` over `𝓐`,
and let `j : 𝓔 → 𝓔'` and `i : 𝓛 → 𝓛'` be base changes along `φ` which commute with the
differentials. If the augmented complex of `R` stays exact after the tensor product with `A₀'`, then
there is an adapted resolution `p' : 𝓔' → 𝓛'` with `p' ∘ j = i ∘ p`, of the same length and with
the modules `A₀' ⊗ V` and `A₀' ⊗ L₀`. The exactness holds if `A₀'` is flat over `A₀`. -/
theorem AdaptedResolution.exists_baseChange (h' : 𝓐'.IsFormAlgebra A₀')
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    {t : ℤ} {𝓔 : DGModule 𝓐 E} {𝓛 : DGModule 𝓐 L} (R : AdaptedResolution A₀ V L₀ t 𝓔 𝓛)
    (hR : Function.Exact (R.d₀.lTensor A₀') ((R.d₀.prod R.p₀).lTensor A₀'))
    {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'} (hj : IsBaseChange φ 𝓔.toGrModule 𝓔'.toGrModule j)
    (hjd : ∀ x, j (𝓔.d x) = 𝓔'.d (j x))
    {𝓛' : DGModule 𝓐' L'} {i : L →ₗ[k] L'} (hi : IsBaseChange φ 𝓛.toGrModule 𝓛'.toGrModule i)
    (hid : ∀ x, i (𝓛.d x) = 𝓛'.d (i x)) :
    ∃ R' : AdaptedResolution A₀' (A₀' ⊗[A₀] V) (A₀' ⊗[A₀] L₀) t 𝓔' 𝓛',
      R'.r = R.r ∧ ∀ x, R'.p (j x) = i (R.p x) := by
  obtain ⟨incV, hV, hV'⟩ := hj.exists_extMap hφ R.bijective_incV
  obtain ⟨incL, hL, hL'⟩ := hi.exists_extMap hφ R.bijective_incL
  obtain ⟨p, hp⟩ := exists_extMap_hom hV' incL (R.p₀.baseChange A₀')
  have hpj : ∀ x, p (j x) = i (R.p x) := fun x ↦ by
    obtain ⟨z, rfl⟩ := R.bijective_incV.2 x
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul a v =>
      have hv : j (R.incV v) = incV (1 ⊗ₜ v) := by rw [hV, one_smul]
      rw [extMap_tmul, hj.map_smul, map_smul, hv, hp, LinearMap.baseChange_tmul, hL, one_smul,
        R.p_smul_incV, hi.map_smul]
  have hd₀ : ∀ i, ∀ v ∈ (R.gr i).baseChange A₀',
      R.d₀.baseChange A₀' v ∈ (R.gr (i + 1)).baseChange A₀' := fun i v hv ↦
    apply_mem_of_mem_baseChange (fun u hu ↦ Submodule.tmul_mem_baseChange_of_mem _ (R.d₀_mem hu)) hv
  have hp₀ : ∀ i ≠ t, ∀ v ∈ (R.gr i).baseChange A₀', R.p₀.baseChange A₀' v = 0 := fun i hi v hv ↦
    (Submodule.mem_bot A₀').1 (apply_mem_of_mem_baseChange (fun u hu ↦ by
      rw [LinearMap.baseChange_tmul, R.p₀_eq_zero hi hu, TensorProduct.tmul_zero]
      exact zero_mem _) hv)
  refine ⟨
    { r := R.r
      gr := fun i ↦ (R.gr i).baseChange A₀'
      decomposition := Decomposition.baseChange R.gr
      gr_eq_bot := fun i hi ↦ by rw [R.gr_eq_bot i hi, Submodule.baseChange_bot]
      projective := fun i ↦ have := R.projective i; projective_baseChange R.gr i
      incV := incV
      incV_mem := fun {i v} hv ↦ by
        exact apply_mem_of_mem_baseChange (P := h'.grBase 𝓔'.toGrModule i) (fun u hu ↦ by
          rw [hV, one_smul]; exact hj.map_mem i _ (R.incV_mem hu)) hv
      bijective_incV := hV'
      incL := incL
      incL_mem := fun l ↦ by
        exact apply_mem_of_mem_baseChange (U := ⊤) (P := h'.grBase 𝓛'.toGrModule t) (fun u _ ↦ by
          rw [hL, one_smul]; exact hi.map_mem t _ (R.incL_mem u))
            (by rw [Submodule.baseChange_top]; exact Submodule.mem_top)
      bijective_incL := hL'
      d₀ := R.d₀.baseChange A₀'
      d₀_mem := fun hv ↦ hd₀ _ _ hv
      d_incV := d_extMap_sub_mem h' hj.toIsSemilinear hjd hV R.d_incV
      p₀ := R.p₀.baseChange A₀'
      p₀_eq_zero := fun hi hv ↦ hp₀ _ hi _ hv
      p₀_surjective := LinearMap.lTensor_surjective A₀' R.p₀_surjective
      p₀_d₀ := fun v ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          show R.p₀ ∘ₗ R.d₀ = 0 from LinearMap.ext R.p₀_d₀, LinearMap.baseChange_zero,
          LinearMap.zero_apply]
      exact_p₀ := fun v hv h₀ ↦ exists_homogeneous_eq hd₀ hv (exists_baseChange_eq hR
        ((Submodule.mem_bot A₀').1 (by
          have := hd₀ t v hv
          rwa [R.gr_eq_bot (t + 1) (.inr (lt_add_one t)), Submodule.baseChange_bot] at this)) h₀)
      d₀_d₀ := fun v ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          show R.d₀ ∘ₗ R.d₀ = 0 from LinearMap.ext R.d₀_d₀, LinearMap.baseChange_zero,
          LinearMap.zero_apply]
      exact_d₀ := fun i hi v hv h₀ ↦ exists_homogeneous_eq hd₀ hv (exists_baseChange_eq hR h₀
        (hp₀ i hi.ne v hv))
      p := p
      p_incV := hp
      p_d := hj.comp_d hjd hid R.p_d hpj }, rfl, hpj⟩

omit [IsScalarTower k A E] [IsScalarTower k A L] [Algebra k A₀] [IsScalarTower k A₀ A]
  [Algebra k A₀'] in
/-- If `A₀'` is flat over `A₀`, then the augmented complex stays exact. -/
theorem AdaptedResolution.exact_lTensor [Module.Flat A₀ A₀'] {t : ℤ} {𝓔 : DGModule 𝓐 E}
    {𝓛 : DGModule 𝓐 L} (R : AdaptedResolution A₀ V L₀ t 𝓔 𝓛) :
    Function.Exact (R.d₀.lTensor A₀') ((R.d₀.prod R.p₀).lTensor A₀') := by
  refine Module.Flat.lTensor_exact A₀' fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (R.exact_ker_p₀ v).1 hv
    exact ⟨_, hu⟩
  · rintro ⟨u, rfl⟩
    exact Prod.ext (R.d₀_d₀ _) (R.p₀_d₀ _)

omit [IsScalarTower k A' L'] in
/-- The composition of a strict morphism with a strict morphism over `φ`. -/
theorem IsStrictHomOver.comp_isStrictHom {𝓦 : GrModule 𝓐 E} {𝓜 : GrModule 𝓐 L}
    {𝓜' : GrModule 𝓐' L'} {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜}
    {t' : PreLInfAlgebroid 𝓜'} {g : L →ₗ[k] L'} (hg : IsStrictHomOver φ t t' g) {p : E →ₗ[A] L}
    (hp : IsStrictHom s t p) : IsStrictHomOver φ s t' (g ∘ₗ p.restrictScalars k) where
  map_mem i x hx := hg.map_mem i _ (hp.map_mem i x hx)
  map_smul a x := (congrArg g (p.map_smul a x)).trans (hg.map_smul a (p x))
  map_q c := ((congrArg g (hp.map_q c)).trans (hg.map_q _)).trans
    (congrArg t'.q (GSym.map_map_of_eq _ _ _ (fun _ ↦ rfl) c))
  map_Q a c := ((congrArg φ.toAlgHom (hp.map_Q a c)).trans (hg.map_Q a _)).trans
    (congrArg (t'.Q _) (GSym.map_map_of_eq _ _ _ (fun _ ↦ rfl) c))

omit [Algebra k A₀] [IsScalarTower k A₀ A] [Algebra k A₀'] [IsScalarTower k A₀' A'] in
/-- **Base change of enhanced adapted resolutions.** Let `p : 𝓔 → 𝓛` be an adapted resolution of a
dg Lie algebroid over `𝓐`, with an `L∞`-algebroid `s` on `𝓔[1]` for which `p[1]` is a strict
morphism. Let `i : 𝓛 → 𝓛'` be a base change along `φ` which is a morphism of dg Lie algebroids over
`φ`, and let `j : 𝓔 → 𝓔'` be a base change which commutes with the differentials. Then there are an
adapted resolution `p' : 𝓔' → 𝓛'` with `p' ∘ j = i ∘ p` and an `L∞`-algebroid `s'` on `𝓔'[1]` with
the given differential, such that `p'[1]` is a strict morphism and `j[1]` is a strict morphism over
`φ`. By `LInfAlgebroid.baseChange_unique` this `s'` is unique. -/
theorem AdaptedResolution.exists_enhanced_baseChange (h' : 𝓐'.IsFormAlgebra A₀')
    (hφ : ∀ r : A₀, φ.toAlgHom (algebraMap A₀ A r) = algebraMap A₀' A' (algebraMap A₀ A₀' r))
    {𝓔 : DGModule 𝓐 E} {𝓛 : DGModule 𝓐 L} (R : AdaptedResolution A₀ V L₀ 0 𝓔 𝓛)
    (hR : Function.Exact (R.d₀.lTensor A₀') ((R.d₀.prod R.p₀).lTensor A₀'))
    {Λ : DGLieAlgebroid 𝓛} {ℓ : LInfAlgebroid 𝓛.shift.toGrModule} (hℓ : Λ.IsShift ℓ)
    {s : LInfAlgebroid 𝓔.shift.toGrModule} (hs : ∀ x, s.q (ι 𝓔.shift.gr x) = 𝓔.shift.d x)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom 𝓐 R.p))
    {𝓛' : DGModule 𝓐' L'} {Λ' : DGLieAlgebroid 𝓛'} {ℓ' : LInfAlgebroid 𝓛'.shift.toGrModule}
    (hℓ' : Λ'.IsShift ℓ')
    {i : L →ₗ[k] L'} (hi : IsBaseChange φ 𝓛.toGrModule 𝓛'.toGrModule i)
    (hid : ∀ x, i (𝓛.d x) = 𝓛'.d (i x))
    (hib : ∀ x y, i (Λ.bracket x y) = Λ'.bracket (i x) (i y))
    (hia : ∀ x a, φ.toAlgHom (Λ.anchor x a) = Λ'.anchor (i x) (φ.toAlgHom a))
    {𝓔' : DGModule 𝓐' E'} {j : E →ₗ[k] E'} (hj : IsBaseChange φ 𝓔.toGrModule 𝓔'.toGrModule j)
    (hjd : ∀ x, j (𝓔.d x) = 𝓔'.d (j x)) :
    ∃ (R' : AdaptedResolution A₀' (A₀' ⊗[A₀] V) (A₀' ⊗[A₀] L₀) 0 𝓔' 𝓛')
      (s' : LInfAlgebroid 𝓔'.shift.toGrModule),
      R'.r = R.r ∧ (∀ x, R'.p (j x) = i (R.p x)) ∧
      (∀ x, s'.q (ι 𝓔'.shift.gr x) = 𝓔'.shift.d x) ∧
      IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid (shiftHom 𝓐' R'.p) ∧
      IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid (shiftLin 𝓐 𝓐' j) := by
  obtain ⟨R', hr, hp'⟩ := R.exists_baseChange h' hφ hR hj hjd hi hid
  have hg := (hℓ.isStrictHomOver hℓ' hi.toIsSemilinear hid hib hia).comp_isStrictHom hp
  obtain ⟨s', p', hpj, hjs, hps⟩ := LInfAlgebroid.exists_baseChange hj.shift s ℓ' hg
  have e : p' = shiftHom 𝓐' R'.p := hj.shift.linearMap_ext fun x ↦ by
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    exact (hpj _).trans (congrArg (shift 𝓐' L') (hp' x).symm)
  exact ⟨R', s', hr, hp', IsStrictHomOver.q_ι_eq_d hj.shift (shiftLin_d hjd) hs hjs, e ▸ hps, hjs⟩

end Adapted

end HolFol
