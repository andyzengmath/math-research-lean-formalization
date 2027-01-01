module

public import HolFol.Algebroid
public import HolFol.Der
public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of dg modules

Let `𝓑` be a graded-commutative dg algebra, which plays the role of an algebra of parameters such as
the polynomial forms on a simplex. For a graded-commutative dg algebra `𝓐` we define the tensor
product `𝓑 ⊗ 𝓐`, with the multiplication `(b ⊗ a) (b' ⊗ a') = (-1) ^ (|a| |b'|) b b' ⊗ a a'`, and
for a dg module `𝓦` over `𝓐` the dg module `𝓑 ⊗ 𝓦` over `𝓑 ⊗ 𝓐`. In the paper the factor `𝓑` is
written on the right. Two homomorphisms `φ` from `𝓑` and `ψ` from `𝓐` to a graded-commutative dg
algebra `𝓒` give the homomorphism `b ⊗ a ↦ φ b * ψ a` from `𝓑 ⊗ 𝓐` to `𝓒`
(`HolFol.CdgaHom.tensorLift`).
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A B B' B'' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] [Ring B''] [Algebra k B'']
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

section TensorDecomposition

variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]
variable {𝒳 : ℤ → Submodule k X} {𝒴 : ℤ → Submodule k Y} [Decomposition 𝒳] [Decomposition 𝒴]

/-- Two linear maps on a tensor product of graded modules agree if they agree on the products of
homogeneous elements. -/
theorem tmul_ext_of_mem {f g : X ⊗[k] Y →ₗ[k] Z}
    (h : ∀ i j, ∀ x ∈ 𝒳 i, ∀ y ∈ 𝒴 j, f (x ⊗ₜ y) = g (x ⊗ₜ y)) : f = g :=
  TensorProduct.ext <| hom_ext_of_mem (𝒲 := 𝒳) fun i x hx ↦
    hom_ext_of_mem (𝒲 := 𝒴) fun j y hy ↦ h i j x hx y hy

variable (e : X ⊗[k] Y ≃ₗ[k] Z) (𝒵 : ℤ → Submodule k Z)

/-- The bilinear map which sends `x` of degree `i` and `y` of degree `j` to the element `x ⊗ y` of
the summand of degree `i + j`. -/
noncomputable def tensorDecomposeAux
    (h : ∀ {i j x y}, x ∈ 𝒳 i → y ∈ 𝒴 j → e (x ⊗ₜ y) ∈ 𝒵 (i + j)) :
    X →ₗ[k] Y →ₗ[k] ⨁ m, 𝒵 m :=
  (DirectSum.toModule k ℤ (Y →ₗ[k] ⨁ m, 𝒵 m) fun i ↦
    ((DirectSum.toModule k ℤ (𝒳 i →ₗ[k] ⨁ m, 𝒵 m) fun j ↦
      (LinearMap.mk₂ k (fun (x : 𝒳 i) (y : 𝒴 j) ↦
        lof k ℤ (fun m ↦ 𝒵 m) (i + j) ⟨e ((x : X) ⊗ₜ (y : Y)), h x.2 y.2⟩)
        (fun x x' y ↦ by
          rw [← map_add]; congr 1; exact Subtype.ext (by simp [TensorProduct.add_tmul]))
        (fun r x y ↦ by
          rw [← map_smul]; congr 1; exact Subtype.ext (by
            change e ((r • (x : X)) ⊗ₜ (y : Y)) = r • e (x ⊗ₜ y)
            rw [← TensorProduct.smul_tmul', map_smul]))
        (fun x y y' ↦ by
          rw [← map_add]; congr 1; exact Subtype.ext (by simp [TensorProduct.tmul_add]))
        (fun r x y ↦ by
          rw [← map_smul]; congr 1; exact Subtype.ext (by simp))).flip) ∘ₗ
      (decomposeLinearEquiv 𝒴).toLinearMap).flip) ∘ₗ
    (decomposeLinearEquiv 𝒳).toLinearMap

theorem tensorDecomposeAux_apply
    (h : ∀ {i j x y}, x ∈ 𝒳 i → y ∈ 𝒴 j → e (x ⊗ₜ y) ∈ 𝒵 (i + j)) {i j : ℤ} {x : X} {y : Y}
    (hx : x ∈ 𝒳 i) (hy : y ∈ 𝒴 j) :
    tensorDecomposeAux e 𝒵 h x y =
      DirectSum.of (fun m ↦ 𝒵 m) (i + j) ⟨e (x ⊗ₜ y), h hx hy⟩ := by
  simp only [tensorDecomposeAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinearEquiv_apply]
  rw [decompose_of_mem 𝒳 hx, ← lof_eq_of k, toModule_lof, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem 𝒴 hy, ← lof_eq_of k, toModule_lof]
  rfl

/-- The tensor product of two graded modules is graded by the total degree. -/
@[reducible]
noncomputable def tensorDecomposition
    (h : ∀ m, 𝒵 m = .span k {z | ∃ i j, i + j = m ∧ ∃ x ∈ 𝒳 i, ∃ y ∈ 𝒴 j, z = e (x ⊗ₜ y)}) :
    Decomposition 𝒵 :=
  have h' : ∀ {i j x y}, x ∈ 𝒳 i → y ∈ 𝒴 j → e (x ⊗ₜ y) ∈ 𝒵 (i + j) := fun {i j x y} hx hy ↦ by
    rw [h]; exact Submodule.subset_span ⟨i, j, rfl, x, hx, y, hy, rfl⟩
  have key : ∀ m z (hz : z ∈ 𝒵 m),
      (TensorProduct.lift (tensorDecomposeAux e 𝒵 h') ∘ₗ e.symm.toLinearMap) z =
        DirectSum.of (fun m ↦ 𝒵 m) m ⟨z, hz⟩ := fun m z hz ↦ by
    have hz' := hz
    rw [h] at hz'
    induction hz' using Submodule.span_induction with
    | zero => rw [map_zero]; exact (map_zero (DirectSum.of (fun m ↦ 𝒵 m) m)).symm
    | add a b ha hb iha ihb =>
      rw [← h] at ha hb
      rw [map_add, iha ha, ihb hb, ← map_add]; rfl
    | smul r a ha iha =>
      rw [← h] at ha
      rw [map_smul, iha ha, ← lof_eq_of k, ← map_smul]; rfl
    | mem z hz' =>
      obtain ⟨i, j, rfl, x, hx, y, hy, rfl⟩ := hz'
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        TensorProduct.lift.tmul, tensorDecomposeAux_apply e 𝒵 h' hx hy]
  .ofLinearMap 𝒵 (TensorProduct.lift (tensorDecomposeAux e 𝒵 h') ∘ₗ e.symm.toLinearMap)
    (by
      have : (DirectSum.coeLinearMap 𝒵 ∘ₗ TensorProduct.lift (tensorDecomposeAux e 𝒵 h')) =
          e.toLinearMap := tmul_ext_of_mem (𝒳 := 𝒳) (𝒴 := 𝒴) fun i j x hx y hy ↦ by
        rw [LinearMap.comp_apply, TensorProduct.lift.tmul, tensorDecomposeAux_apply e 𝒵 h' hx hy,
          ← lof_eq_of k, DirectSum.coeLinearMap_lof]
        rfl
      rw [← LinearMap.comp_assoc, this]
      exact LinearMap.ext fun z ↦ by simp)
    (DirectSum.linearMap_ext k fun m ↦ LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        key m z z.2]
      rfl)

end TensorDecomposition

theorem Cdga.d_one (𝓐 : Cdga k A) : 𝓐.d 1 = 0 := by
  have h := 𝓐.d_mul (SetLike.GradedOne.one_mem (A := 𝓐.gr)) 1
  rw [Int.negOnePow_zero, one_smul, mul_one, mul_one, one_mul] at h
  exact left_eq_add.1 h

/-- A homomorphism of graded-commutative dg algebras. -/
structure CdgaHom (𝓑 : Cdga k B) (𝓑' : Cdga k B') where
  /-- The underlying homomorphism of algebras. -/
  toAlgHom : B →ₐ[k] B'
  map_mem : ∀ {i b}, b ∈ 𝓑.gr i → toAlgHom b ∈ 𝓑'.gr i
  map_d : ∀ b, toAlgHom (𝓑.d b) = 𝓑'.d (toAlgHom b)

namespace CdgaHom

variable {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {𝓑'' : Cdga k B''}

@[ext]
theorem ext {φ ψ : CdgaHom 𝓑 𝓑'} (h : ∀ b, φ.toAlgHom b = ψ.toAlgHom b) : φ = ψ := by
  cases φ; cases ψ; congr; exact AlgHom.ext h

variable (𝓑) in
/-- The identity. -/
def id : CdgaHom 𝓑 𝓑 := ⟨.id k B, fun h ↦ h, fun _ ↦ rfl⟩

/-- The composition of two homomorphisms. -/
def comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑') : CdgaHom 𝓑 𝓑'' :=
  ⟨ψ.toAlgHom.comp φ.toAlgHom, fun h ↦ ψ.map_mem (φ.map_mem h),
    fun b ↦ by simp [φ.map_d, ψ.map_d]⟩

end CdgaHom

section Alg

variable (𝓑 : Cdga k B) (𝓐 : Cdga k A)

/-- The algebra which underlies `𝓑 ⊗ 𝓐`. -/
abbrev TAlg : Type _ := 𝓑.gr ᵍ⊗[k] 𝓐.gr

/-- The element `b ⊗ a` of `𝓑 ⊗ 𝓐`. -/
noncomputable def tm : B →ₗ[k] A →ₗ[k] TAlg 𝓑 𝓐 :=
  (TensorProduct.mk k B A).compr₂ (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).toLinearMap

variable {𝓑 𝓐}

theorem tm_mul_tm {i j : ℤ} {a : A} {b' : B} (ha : a ∈ 𝓐.gr i) (hb' : b' ∈ 𝓑.gr j) (b : B)
    (a' : A) :
    tm 𝓑 𝓐 b a * tm 𝓑 𝓐 b' a' = (i * j).negOnePow • tm 𝓑 𝓐 (b * b') (a * a') :=
  GradedTensorProduct.tmul_coe_mul_coe_tmul (R := k) 𝓑.gr 𝓐.gr b ⟨a, ha⟩ ⟨b', hb'⟩ a'

theorem tm_one_one : tm 𝓑 𝓐 1 1 = 1 := rfl

theorem tm_ext {X : Type*} [AddCommGroup X] [Module k X] {f g : TAlg 𝓑 𝓐 →ₗ[k] X}
    (h : ∀ i j, ∀ b ∈ 𝓑.gr i, ∀ a ∈ 𝓐.gr j, f (tm 𝓑 𝓐 b a) = g (tm 𝓑 𝓐 b a)) : f = g :=
  GradedTensorProduct.hom_ext 𝓑.gr 𝓐.gr <| tmul_ext_of_mem (𝒳 := 𝓑.gr) (𝒴 := 𝓐.gr) h

theorem tm_units_smul_left (u : ℤˣ) (b : B) (a : A) :
    tm 𝓑 𝓐 (u • b) a = u • tm 𝓑 𝓐 b a := by
  rw [map_units_smul, LinearMap.smul_apply]

theorem tm_units_smul_right (u : ℤˣ) (b : B) (a : A) :
    tm 𝓑 𝓐 b (u • a) = u • tm 𝓑 𝓐 b a := map_units_smul _ _ _

variable (𝓑 𝓐)

/-- The elements of total degree `m` of `𝓑 ⊗ 𝓐`. -/
noncomputable def tensorGr (m : ℤ) : Submodule k (TAlg 𝓑 𝓐) :=
  .span k {x | ∃ i j, i + j = m ∧ ∃ b ∈ 𝓑.gr i, ∃ a ∈ 𝓐.gr j, x = tm 𝓑 𝓐 b a}

variable {𝓑 𝓐} in
/-- To show that a linear map sends elements of total degree `m` to a submodule, it is enough to
consider products of homogeneous elements. -/
theorem map_mem_of_mem_tensorGr {X : Type*} [AddCommGroup X] [Module k X] {m : ℤ}
    (f : TAlg 𝓑 𝓐 →ₗ[k] X) (S : Submodule k X)
    (h : ∀ i j, i + j = m → ∀ b ∈ 𝓑.gr i, ∀ a ∈ 𝓐.gr j, f (tm 𝓑 𝓐 b a) ∈ S)
    {x : TAlg 𝓑 𝓐} (hx : x ∈ tensorGr 𝓑 𝓐 m) : f x ∈ S := by
  have h' : tensorGr 𝓑 𝓐 m ≤ S.comap f := Submodule.span_le.2 (by
    rintro _ ⟨i, j, hij, b, hb, a, ha, rfl⟩
    exact h i j hij b hb a ha)
  exact h' hx

variable {𝓑 𝓐} in
/-- Two linear maps agree on elements of total degree `m` if they agree on products of homogeneous
elements. -/
theorem eq_of_mem_tensorGr {X : Type*} [AddCommGroup X] [Module k X] {m : ℤ}
    (f g : TAlg 𝓑 𝓐 →ₗ[k] X)
    (h : ∀ i j, i + j = m → ∀ b ∈ 𝓑.gr i, ∀ a ∈ 𝓐.gr j, f (tm 𝓑 𝓐 b a) = g (tm 𝓑 𝓐 b a))
    {x : TAlg 𝓑 𝓐} (hx : x ∈ tensorGr 𝓑 𝓐 m) : f x = g x := by
  have := map_mem_of_mem_tensorGr (f - g) ⊥ (fun i j hij b hb a ha ↦ by
    simp [h i j hij b hb a ha]) hx
  simpa [sub_eq_zero] using this

theorem tm_mem_tensorGr {i j m : ℤ} (hm : i + j = m) {b : B} {a : A} (hb : b ∈ 𝓑.gr i)
    (ha : a ∈ 𝓐.gr j) : tm 𝓑 𝓐 b a ∈ tensorGr 𝓑 𝓐 m :=
  Submodule.subset_span ⟨i, j, hm, b, hb, a, ha, rfl⟩

/-- The multiplication from the left as a linear map. -/
noncomputable def tensorMulL (x : TAlg 𝓑 𝓐) : TAlg 𝓑 𝓐 →ₗ[k] TAlg 𝓑 𝓐 :=
  GradedTensorProduct.mulHom 𝓑.gr 𝓐.gr x

/-- The multiplication from the right as a linear map. -/
noncomputable def tensorMulR (x : TAlg 𝓑 𝓐) : TAlg 𝓑 𝓐 →ₗ[k] TAlg 𝓑 𝓐 :=
  (GradedTensorProduct.mulHom 𝓑.gr 𝓐.gr).flip x

theorem tensorMulL_apply (x y : TAlg 𝓑 𝓐) : tensorMulL 𝓑 𝓐 x y = x * y := rfl

theorem tensorMulR_apply (x y : TAlg 𝓑 𝓐) : tensorMulR 𝓑 𝓐 x y = y * x := rfl

variable {𝓑 𝓐} in
/-- The linear map which underlies a homomorphism of algebras on `𝓑 ⊗ 𝓐`. -/
noncomputable def algHomLin {C : Type*} [Ring C] [Algebra k C] (φ : TAlg 𝓑 𝓐 →ₐ[k] C) :
    TAlg 𝓑 𝓐 →ₗ[k] C := φ.toLinearMap

variable {𝓑 𝓐} in
theorem tensor_mul_units_smul (u : ℤˣ) (x y : TAlg 𝓑 𝓐) : x * u • y = u • (x * y) :=
  map_units_smul (tensorMulL 𝓑 𝓐 x) u y

theorem tensorGr_mul_mem {m n : ℤ} {x y : TAlg 𝓑 𝓐} (hx : x ∈ tensorGr 𝓑 𝓐 m)
    (hy : y ∈ tensorGr 𝓑 𝓐 n) : x * y ∈ tensorGr 𝓑 𝓐 (m + n) := by
  refine map_mem_of_mem_tensorGr (tensorMulR 𝓑 𝓐 y) _ (fun i j hij b hb a ha ↦ ?_) hx
  refine map_mem_of_mem_tensorGr (tensorMulL 𝓑 𝓐 (tm 𝓑 𝓐 b a)) _
    (fun i' j' hij' b' hb' a' ha' ↦ ?_) hy
  rw [tensorMulL_apply, tm_mul_tm ha hb']
  exact units_smul_mem _ _ (tm_mem_tensorGr 𝓑 𝓐 (by omega)
    (SetLike.GradedMul.mul_mem hb hb') (SetLike.GradedMul.mul_mem ha ha'))

noncomputable instance : GradedAlgebra (tensorGr 𝓑 𝓐) where
  one_mem := tm_mem_tensorGr 𝓑 𝓐 (add_zero 0) SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ := tensorGr_mul_mem 𝓑 𝓐
  toDecomposition := tensorDecomposition (𝒳 := 𝓑.gr) (𝒴 := 𝓐.gr)
    (GradedTensorProduct.of k 𝓑.gr 𝓐.gr) (tensorGr 𝓑 𝓐) fun _ ↦ rfl

/-- The differential of `𝓑 ⊗ 𝓐`. -/
noncomputable def tensorD : TAlg 𝓑 𝓐 →ₗ[k] TAlg 𝓑 𝓐 :=
  (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).toLinearMap ∘ₗ
    (TensorProduct.map 𝓑.d .id + TensorProduct.map (sg 𝓑.gr 1) 𝓐.d) ∘ₗ
      (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.toLinearMap

variable {𝓑 𝓐} in
theorem tensorD_tm {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (a : A) :
    tensorD 𝓑 𝓐 (tm 𝓑 𝓐 b a) = tm 𝓑 𝓐 (𝓑.d b) a + i.negOnePow • tm 𝓑 𝓐 b (𝓐.d a) := by
  have h : tensorD 𝓑 𝓐 (tm 𝓑 𝓐 b a) =
      tm 𝓑 𝓐 (𝓑.d b) a + tm 𝓑 𝓐 (sg 𝓑.gr 1 b) (𝓐.d a) := rfl
  rw [h, sg_apply hb, one_mul, tm_units_smul_left]

variable {𝓑 𝓐} in
theorem tensor_comm {i j : ℤ} {x y : TAlg 𝓑 𝓐} (hx : x ∈ tensorGr 𝓑 𝓐 i)
    (hy : y ∈ tensorGr 𝓑 𝓐 j) : x * y = (i * j).negOnePow • (y * x) := by
  refine eq_of_mem_tensorGr (tensorMulR 𝓑 𝓐 y) ((i * j).negOnePow • tensorMulL 𝓑 𝓐 y)
    (fun i₁ i₂ hi b hb a ha ↦ ?_) hx
  refine eq_of_mem_tensorGr (tensorMulL 𝓑 𝓐 (tm 𝓑 𝓐 b a))
    ((i * j).negOnePow • tensorMulR 𝓑 𝓐 (tm 𝓑 𝓐 b a))
    (fun j₁ j₂ hj b' hb' a' ha' ↦ ?_) hy
  subst hi hj
  rw [LinearMap.smul_apply, tensorMulL_apply, tensorMulR_apply, tm_mul_tm ha hb',
    tm_mul_tm ha' hb, 𝓑.comm hb hb', 𝓐.comm ha ha', tm_units_smul_left, tm_units_smul_right]
  simp only [negOnePow_smul_smul]
  congr 1
  sign

variable {𝓑 𝓐} in
theorem tensorD_mem {i : ℤ} {x : TAlg 𝓑 𝓐} (hx : x ∈ tensorGr 𝓑 𝓐 i) :
    tensorD 𝓑 𝓐 x ∈ tensorGr 𝓑 𝓐 (i + 1) := by
  refine map_mem_of_mem_tensorGr _ _ (fun i₁ i₂ hi b hb a ha ↦ ?_) hx
  rw [tensorD_tm hb]
  exact add_mem (tm_mem_tensorGr 𝓑 𝓐 (by omega) (𝓑.d_mem hb) ha)
    (units_smul_mem _ _ (tm_mem_tensorGr 𝓑 𝓐 (by omega) hb (𝓐.d_mem ha)))

variable {𝓑 𝓐} in
theorem tensorD_mul {i : ℤ} {x : TAlg 𝓑 𝓐} (hx : x ∈ tensorGr 𝓑 𝓐 i) (y : TAlg 𝓑 𝓐) :
    tensorD 𝓑 𝓐 (x * y) = tensorD 𝓑 𝓐 x * y + i.negOnePow • (x * tensorD 𝓑 𝓐 y) := by
  refine eq_of_mem_tensorGr (tensorD 𝓑 𝓐 ∘ₗ tensorMulR 𝓑 𝓐 y)
    (tensorMulR 𝓑 𝓐 y ∘ₗ tensorD 𝓑 𝓐 +
      i.negOnePow • tensorMulR 𝓑 𝓐 (tensorD 𝓑 𝓐 y)) (fun i₁ i₂ hi b hb a ha ↦ ?_) hx
  refine LinearMap.congr_fun (f := tensorD 𝓑 𝓐 ∘ₗ tensorMulL 𝓑 𝓐 (tm 𝓑 𝓐 b a))
    (g := tensorMulL 𝓑 𝓐 (tensorD 𝓑 𝓐 (tm 𝓑 𝓐 b a)) +
      i.negOnePow • tensorMulL 𝓑 𝓐 (tm 𝓑 𝓐 b a) ∘ₗ tensorD 𝓑 𝓐)
    (tm_ext fun j₁ j₂ b' hb' a' ha' ↦ ?_) y
  subst hi
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    tensorMulL_apply]
  rw [tm_mul_tm ha hb', map_units_smul, tensorD_tm (SetLike.GradedMul.mul_mem hb hb'),
    tensorD_tm hb, tensorD_tm hb', 𝓑.d_mul hb, 𝓐.d_mul ha, add_mul, mul_add, smul_mul_assoc,
    tensor_mul_units_smul, tm_mul_tm ha hb', tm_mul_tm (𝓐.d_mem ha) hb', tm_mul_tm ha (𝓑.d_mem hb'),
    tm_mul_tm ha hb']
  simp only [map_add, LinearMap.add_apply, tm_units_smul_left, tm_units_smul_right, smul_add,
    negOnePow_smul_smul]
  rw [show (i₂ * j₁ + i₁).negOnePow = (i₁ + i₂ + i₂ * (j₁ + 1)).negOnePow by sign,
    show (i₂ * j₁ + (i₁ + j₁)).negOnePow = (i₁ + (i₂ + 1) * j₁).negOnePow by sign,
    show (i₂ * j₁ + (i₁ + j₁ + i₂)).negOnePow = (i₁ + i₂ + (j₁ + i₂ * j₁)).negOnePow by sign]
  abel

variable {𝓑 𝓐} in
theorem tensorD_tensorD (x : TAlg 𝓑 𝓐) : tensorD 𝓑 𝓐 (tensorD 𝓑 𝓐 x) = 0 := by
  refine LinearMap.congr_fun (f := tensorD 𝓑 𝓐 ∘ₗ tensorD 𝓑 𝓐) (g := 0)
    (tm_ext fun i j b hb a ha ↦ ?_) x
  rw [LinearMap.comp_apply, tensorD_tm hb, map_add, map_units_smul, tensorD_tm (𝓑.d_mem hb),
    tensorD_tm hb, 𝓑.d_d, 𝓐.d_d, map_zero, map_zero, smul_zero, LinearMap.zero_apply,
    Int.negOnePow_succ, Units.neg_smul]
  simp

/-- The tensor product `𝓑 ⊗ 𝓐`, with the differential `d (b ⊗ a) = d b ⊗ a + (-1) ^ |b| b ⊗ d a`. -/
noncomputable def Cdga.tensor : Cdga k (TAlg 𝓑 𝓐) where
  gr := tensorGr 𝓑 𝓐
  d := (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).toLinearMap ∘ₗ
    (TensorProduct.map 𝓑.d .id + TensorProduct.map (sg 𝓑.gr 1) 𝓐.d) ∘ₗ
      (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.toLinearMap
  comm := tensor_comm
  d_mem := tensorD_mem
  d_mul := tensorD_mul
  d_d := tensorD_tensorD

variable {𝓑 𝓐}

theorem tm_mem {i j : ℤ} {b : B} {a : A} (hb : b ∈ 𝓑.gr i) (ha : a ∈ 𝓐.gr j) :
    tm 𝓑 𝓐 b a ∈ (𝓑.tensor 𝓐).gr (i + j) :=
  Submodule.subset_span ⟨i, j, rfl, b, hb, a, ha, rfl⟩

theorem tensor_d_tm {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (a : A) :
    (𝓑.tensor 𝓐).d (tm 𝓑 𝓐 b a) = tm 𝓑 𝓐 (𝓑.d b) a + i.negOnePow • tm 𝓑 𝓐 b (𝓐.d a) :=
  tensorD_tm hb a

theorem Cdga.IsNonneg.tensor (h𝓑 : 𝓑.IsNonneg) (h𝓐 : 𝓐.IsNonneg) :
    (𝓑.tensor 𝓐).IsNonneg := by
  intro m hm
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  refine eq_of_mem_tensorGr .id 0 (fun i j hij b hb a ha ↦ ?_) hx
  rcases lt_or_ge i 0 with hi | hi
  · rw [h𝓑 i hi, Submodule.mem_bot] at hb
    simp [hb]
  · rw [h𝓐 j (by omega), Submodule.mem_bot] at ha
    simp [ha]

variable (𝓑 𝓐) in
/-- The inclusion `a ↦ 1 ⊗ a`. -/
noncomputable def inclA : CdgaHom 𝓐 (𝓑.tensor 𝓐) where
  toAlgHom := GradedTensorProduct.includeRight 𝓑.gr 𝓐.gr
  map_mem {i _} ha := tm_mem_tensorGr 𝓑 𝓐 (zero_add i) SetLike.GradedOne.one_mem ha
  map_d a := by
    refine Eq.trans ?_ (tensorD_tm (𝓑 := 𝓑) (𝓐 := 𝓐) SetLike.GradedOne.one_mem a).symm
    rw [𝓑.d_one, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]
    rfl

variable (𝓑 𝓐) in
/-- The inclusion `b ↦ b ⊗ 1`. -/
noncomputable def inclB : CdgaHom 𝓑 (𝓑.tensor 𝓐) where
  toAlgHom := GradedTensorProduct.includeLeft 𝓑.gr 𝓐.gr
  map_mem {i _} hb := tm_mem_tensorGr 𝓑 𝓐 (add_zero i) hb SetLike.GradedOne.one_mem
  map_d := LinearMap.congr_fun (f := (tm 𝓑 𝓐).flip 1 ∘ₗ 𝓑.d)
    (g := tensorD 𝓑 𝓐 ∘ₗ (tm 𝓑 𝓐).flip 1) <| hom_ext_of_mem (𝒲 := 𝓑.gr) fun i b hb ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
        tensorD_tm hb, 𝓐.d_one, map_zero, smul_zero, add_zero]

theorem inclB_apply (b : B) : (inclB 𝓑 𝓐).toAlgHom b = tm 𝓑 𝓐 b 1 := rfl

theorem inclA_apply (a : A) : (inclA 𝓑 𝓐).toAlgHom a = tm 𝓑 𝓐 1 a := rfl

namespace CdgaHom

section Lift

variable {C : Type*} [Ring C] [Algebra k C] {𝓒 : Cdga k C} (φ : CdgaHom 𝓑 𝓒) (ψ : CdgaHom 𝓐 𝓒)

/-- The homomorphism of algebras `b ⊗ a ↦ φ b * ψ a`. It is multiplicative because `𝓒` is
commutative in the graded sense. -/
noncomputable def tensorLiftAlg : TAlg 𝓑 𝓐 →ₐ[k] C :=
  GradedTensorProduct.lift 𝓑.gr 𝓐.gr φ.toAlgHom ψ.toAlgHom fun i j b a ↦ by
    have h := 𝓒.comm (φ.map_mem b.2) (ψ.map_mem a.2)
    rwa [mul_comm i j] at h

theorem tensorLiftAlg_tm (b : B) (a : A) :
    algHomLin (tensorLiftAlg φ ψ) (tm 𝓑 𝓐 b a) = φ.toAlgHom b * ψ.toAlgHom a := rfl

/-- **The homomorphism `b ⊗ a ↦ φ b * ψ a`** from the tensor product `𝓑 ⊗ 𝓐` to a
graded-commutative dg algebra `𝓒`, for homomorphisms `φ` from `𝓑` to `𝓒` and `ψ` from `𝓐`
to `𝓒`. -/
noncomputable def tensorLift : CdgaHom (𝓑.tensor 𝓐) 𝓒 where
  toAlgHom := tensorLiftAlg φ ψ
  map_mem {m _} hx := map_mem_of_mem_tensorGr (algHomLin (tensorLiftAlg φ ψ)) (𝓒.gr m)
    (fun i j hij b hb a ha ↦ by
      rw [tensorLiftAlg_tm, ← hij]
      exact SetLike.mul_mem_graded (φ.map_mem hb) (ψ.map_mem ha)) hx
  map_d := LinearMap.congr_fun (f := algHomLin (tensorLiftAlg φ ψ) ∘ₗ tensorD 𝓑 𝓐)
    (g := 𝓒.d ∘ₗ algHomLin (tensorLiftAlg φ ψ)) (tm_ext fun i j b hb a ha ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorD_tm hb, map_add, map_units_smul,
        tensorLiftAlg_tm, tensorLiftAlg_tm, tensorLiftAlg_tm, 𝓒.d_mul (φ.map_mem hb), φ.map_d,
        ψ.map_d])

theorem tensorLift_tm (b : B) (a : A) :
    (tensorLift φ ψ).toAlgHom (tm 𝓑 𝓐 b a) = φ.toAlgHom b * ψ.toAlgHom a := rfl

end Lift

/-- The homomorphism `b ⊗ a ↦ φ b ⊗ a`. -/
noncomputable def tensor {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑') (𝓐 : Cdga k A) :
    CdgaHom (𝓑.tensor 𝓐) (𝓑'.tensor 𝓐) := tensorLift ((inclB 𝓑' 𝓐).comp φ) (inclA 𝓑' 𝓐)

theorem tensor_tm {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑') (b : B) (a : A) :
    (φ.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 b a) = tm 𝓑' 𝓐 (φ.toAlgHom b) a := by
  change tm 𝓑' 𝓐 (φ.toAlgHom b) 1 * tm 𝓑' 𝓐 1 a = _
  rw [tm_mul_tm SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem, mul_zero,
    Int.negOnePow_zero, one_smul, mul_one, one_mul]

end CdgaHom

end Alg

section Mod

variable (𝓑 : Cdga k B) {𝓐 : Cdga k A}

/-- The module which underlies `𝓑 ⊗ 𝓦`. -/
@[nolint unusedArguments]
def TMod {B : Type*} [Ring B] [Algebra k B] (_ : Cdga k B) (_ : GrModule 𝓐 W) : Type _ := B ⊗[k] W

variable (𝓦 : GrModule 𝓐 W)

noncomputable instance : AddCommGroup (TMod 𝓑 𝓦) := inferInstanceAs (AddCommGroup (B ⊗[k] W))

noncomputable instance : Module k (TMod 𝓑 𝓦) := inferInstanceAs (Module k (B ⊗[k] W))

/-- The element `b ⊗ x` of `𝓑 ⊗ 𝓦`. -/
noncomputable def tmk : B →ₗ[k] W →ₗ[k] TMod 𝓑 𝓦 := TensorProduct.mk k B W

/-- The action `a • (b ⊗ x) = (-1) ^ (|a| |b|) b ⊗ a x` of `𝓐` on `𝓑 ⊗ 𝓦`, as a linear map. -/
noncomputable def signAct : A →ₗ[k] Module.End k (TMod 𝓑 𝓦) :=
  (DirectSum.toModule k ℤ (Module.End k (B ⊗[k] W)) fun i ↦
    (TensorProduct.mapBilinear (.id k) B W B W (sg 𝓑.gr i)) ∘ₗ
      (Algebra.lsmul k k W).toLinearMap ∘ₗ (𝓐.gr i).subtype) ∘ₗ
        (decomposeLinearEquiv 𝓐.gr).toLinearMap

variable {𝓑 𝓦}

theorem signAct_tmk {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (b : B) (x : W) :
    signAct 𝓑 𝓦 a (tmk 𝓑 𝓦 b x) = tmk 𝓑 𝓦 (sg 𝓑.gr i b) (a • x) := by
  have h : decomposeLinearEquiv 𝓐.gr a = lof k ℤ (fun i ↦ 𝓐.gr i) i ⟨a, ha⟩ := by
    rw [decomposeLinearEquiv_apply, decompose_of_mem 𝓐.gr ha]
    rfl
  have h' := toModule_lof (R := k) (M := fun i ↦ 𝓐.gr i) (φ := fun i ↦
    (TensorProduct.mapBilinear (.id k) B W B W (sg 𝓑.gr i)) ∘ₗ
      (Algebra.lsmul k k W).toLinearMap ∘ₗ (𝓐.gr i).subtype) i ⟨a, ha⟩
  exact LinearMap.congr_fun ((congrArg (DirectSum.toModule k ℤ (Module.End k (B ⊗[k] W)) _)
    h).trans h') (b ⊗ₜ x)

omit [IsScalarTower k A W] in
theorem tmk_ext {X : Type*} [AddCommGroup X] [Module k X] {f g : TMod 𝓑 𝓦 →ₗ[k] X}
    (h : ∀ i j, ∀ b ∈ 𝓑.gr i, ∀ x ∈ 𝓦.gr j, f (tmk 𝓑 𝓦 b x) = g (tmk 𝓑 𝓦 b x)) : f = g :=
  tmul_ext_of_mem (𝒳 := 𝓑.gr) (𝒴 := 𝓦.gr) h

omit [IsScalarTower k A W] in
theorem tmk_units_smul_left (u : ℤˣ) (b : B) (x : W) :
    tmk 𝓑 𝓦 (u • b) x = u • tmk 𝓑 𝓦 b x := by
  rw [map_units_smul, LinearMap.smul_apply]

omit [IsScalarTower k A W] in
theorem tmk_units_smul_right (u : ℤˣ) (b : B) (x : W) :
    tmk 𝓑 𝓦 b (u • x) = u • tmk 𝓑 𝓦 b x := map_units_smul _ _ _

variable (𝓑 𝓦)

theorem signAct_one : signAct 𝓑 𝓦 1 = 1 :=
  tmk_ext fun i j b hb x hx ↦ by
    rw [signAct_tmk SetLike.GradedOne.one_mem, sg_zero, one_smul]
    rfl

theorem signAct_mul (a a' : A) : signAct 𝓑 𝓦 (a * a') = signAct 𝓑 𝓦 a * signAct 𝓑 𝓦 a' := by
  induction a using Decomposition.inductionOn 𝓐.gr with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add a₁ a₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | homogeneous a =>
    induction a' using Decomposition.inductionOn 𝓐.gr with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add a₁ a₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | homogeneous a' =>
      refine tmk_ext fun i j b hb x hx ↦ ?_
      rw [signAct_tmk (SetLike.GradedMul.mul_mem a.2 a'.2), mul_apply_eq_comp,
        signAct_tmk a'.2, signAct_tmk a.2, sg_sg, mul_smul]

/-- The action of `𝓑` on `𝓑 ⊗ 𝓦` from the left. -/
noncomputable def leftAct : B →ₐ[k] Module.End k (TMod 𝓑 𝓦) :=
  (Module.End.rTensorAlgHom k B W).comp (Algebra.lmul k B)

omit [IsScalarTower k A W] in
theorem leftAct_tmk (b b' : B) (x : W) :
    leftAct 𝓑 𝓦 b (tmk 𝓑 𝓦 b' x) = tmk 𝓑 𝓦 (b * b') x := rfl

theorem leftAct_mul_signAct {i j : ℤ} {b : B} {a : A} (hb : b ∈ 𝓑.gr i) (ha : a ∈ 𝓐.gr j) :
    leftAct 𝓑 𝓦 b * signAct 𝓑 𝓦 a =
      (-1 : ℤˣ) ^ (j * i) • (signAct 𝓑 𝓦 a * leftAct 𝓑 𝓦 b) := by
  change _ = (j * i).negOnePow • (signAct 𝓑 𝓦 a * leftAct 𝓑 𝓦 b)
  refine tmk_ext fun i' j' b' hb' x hx ↦ ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, leftAct_tmk,
    signAct_tmk ha, signAct_tmk ha, sg_apply hb', sg_apply (SetLike.GradedMul.mul_mem hb hb'),
    tmk_units_smul_left, tmk_units_smul_left, map_units_smul, leftAct_tmk, negOnePow_smul_smul]
  congr 1
  sign

/-- The action of `𝓑 ⊗ 𝓐` on `𝓑 ⊗ 𝓦` as a homomorphism of algebras. -/
noncomputable def tensorAct : TAlg 𝓑 𝓐 →ₐ[k] Module.End k (TMod 𝓑 𝓦) :=
  GradedTensorProduct.lift 𝓑.gr 𝓐.gr
    ((Module.End.rTensorAlgHom k B W).comp (Algebra.lmul k B))
    (AlgHom.ofLinearMap (signAct 𝓑 𝓦) (signAct_one 𝓑 𝓦) (signAct_mul 𝓑 𝓦))
    fun _ _ b a ↦ leftAct_mul_signAct 𝓑 𝓦 b.2 a.2

noncomputable instance : Module (TAlg 𝓑 𝓐) (TMod 𝓑 𝓦) :=
  Module.compHom (TMod 𝓑 𝓦) (tensorAct 𝓑 𝓦).toRingHom

instance : IsScalarTower k (TAlg 𝓑 𝓐) (TMod 𝓑 𝓦) where
  smul_assoc r t y := LinearMap.congr_fun (map_smul (tensorAct 𝓑 𝓦) r t) y

variable {𝓑 𝓦}

/-- `(b ⊗ a) (b' ⊗ x) = (-1) ^ (|a| |b'|) b b' ⊗ a x`. -/
theorem tm_smul_tmk {i j : ℤ} {a : A} {b' : B} (ha : a ∈ 𝓐.gr i) (hb' : b' ∈ 𝓑.gr j) (b : B)
    (x : W) :
    tm 𝓑 𝓐 b a • tmk 𝓑 𝓦 b' x = (i * j).negOnePow • tmk 𝓑 𝓦 (b * b') (a • x) := by
  change leftAct 𝓑 𝓦 b (signAct 𝓑 𝓦 a (tmk 𝓑 𝓦 b' x)) = _
  rw [signAct_tmk ha, sg_apply hb', tmk_units_smul_left, map_units_smul, leftAct_tmk]

variable (𝓑 𝓦) in
/-- The action of `𝓑 ⊗ 𝓐` on `𝓑 ⊗ 𝓦` as a bilinear map. -/
noncomputable def tensorSmulL : TAlg 𝓑 𝓐 →ₗ[k] TMod 𝓑 𝓦 →ₗ[k] TMod 𝓑 𝓦 := algHomLin (tensorAct 𝓑 𝓦)

theorem tensorSmulL_apply (t : TAlg 𝓑 𝓐) (y : TMod 𝓑 𝓦) : tensorSmulL 𝓑 𝓦 t y = t • y := rfl

variable (𝓑 𝓦) in
/-- The elements of total degree `m` of `𝓑 ⊗ 𝓦`. -/
noncomputable def tmodGr (m : ℤ) : Submodule k (TMod 𝓑 𝓦) :=
  .span k {y | ∃ i j, i + j = m ∧ ∃ b ∈ 𝓑.gr i, ∃ x ∈ 𝓦.gr j, y = tmk 𝓑 𝓦 b x}

omit [IsScalarTower k A W] in
theorem tmk_mem_tmodGr {i j m : ℤ} (hm : i + j = m) {b : B} {x : W} (hb : b ∈ 𝓑.gr i)
    (hx : x ∈ 𝓦.gr j) : tmk 𝓑 𝓦 b x ∈ tmodGr 𝓑 𝓦 m :=
  Submodule.subset_span ⟨i, j, hm, b, hb, x, hx, rfl⟩

omit [IsScalarTower k A W] in
/-- To show that a linear map sends elements of total degree `m` to a submodule, it is enough to
consider products of homogeneous elements. -/
theorem map_mem_of_mem_tmodGr {X : Type*} [AddCommGroup X] [Module k X] {m : ℤ}
    (f : TMod 𝓑 𝓦 →ₗ[k] X) (S : Submodule k X)
    (h : ∀ i j, i + j = m → ∀ b ∈ 𝓑.gr i, ∀ x ∈ 𝓦.gr j, f (tmk 𝓑 𝓦 b x) ∈ S)
    {y : TMod 𝓑 𝓦} (hy : y ∈ tmodGr 𝓑 𝓦 m) : f y ∈ S := by
  have h' : tmodGr 𝓑 𝓦 m ≤ S.comap f := Submodule.span_le.2 (by
    rintro _ ⟨i, j, hij, b, hb, x, hx, rfl⟩
    exact h i j hij b hb x hx)
  exact h' hy

theorem tmodGr_smul_mem {m n : ℤ} {t : TAlg 𝓑 𝓐} {y : TMod 𝓑 𝓦} (ht : t ∈ tensorGr 𝓑 𝓐 m)
    (hy : y ∈ tmodGr 𝓑 𝓦 n) : t • y ∈ tmodGr 𝓑 𝓦 (m + n) := by
  refine map_mem_of_mem_tensorGr ((tensorSmulL 𝓑 𝓦).flip y) _ (fun i j hij b hb a ha ↦ ?_) ht
  refine map_mem_of_mem_tmodGr (tensorSmulL 𝓑 𝓦 (tm 𝓑 𝓐 b a)) _
    (fun i' j' hij' b' hb' x hx ↦ ?_) hy
  rw [tensorSmulL_apply, tm_smul_tmk ha hb']
  exact units_smul_mem _ _ (tmk_mem_tmodGr (by omega)
    (SetLike.GradedMul.mul_mem hb hb') (𝓦.smul_mem ha hx))

omit [IsScalarTower k A W] in
/-- Two bilinear maps on `𝓑 ⊗ 𝓐` and `𝓑 ⊗ 𝓦` agree if they agree on products of homogeneous
elements. -/
theorem tm_tmk_ext {X : Type*} [AddCommGroup X] [Module k X]
    {f g : TAlg 𝓑 𝓐 →ₗ[k] TMod 𝓑 𝓦 →ₗ[k] X}
    (h : ∀ i j i' j', ∀ b ∈ 𝓑.gr i, ∀ a ∈ 𝓐.gr j, ∀ b' ∈ 𝓑.gr i', ∀ x ∈ 𝓦.gr j',
      f (tm 𝓑 𝓐 b a) (tmk 𝓑 𝓦 b' x) = g (tm 𝓑 𝓐 b a) (tmk 𝓑 𝓦 b' x)) : f = g :=
  tm_ext fun i j b hb a ha ↦ tmk_ext fun i' j' b' hb' x hx ↦ h i j i' j' b hb a ha b' hb' x hx

variable (𝓑 𝓦)

/-- The graded module `𝓑 ⊗ 𝓦`. -/
noncomputable def GrModule.tensor : GrModule (𝓑.tensor 𝓐) (TMod 𝓑 𝓦) where
  gr m := .span k {y | ∃ i j, i + j = m ∧ ∃ b ∈ 𝓑.gr i, ∃ x ∈ 𝓦.gr j, y = tmk 𝓑 𝓦 b x}
  decomposition := tensorDecomposition (𝒳 := 𝓑.gr) (𝒴 := 𝓦.gr)
    (LinearEquiv.refl k (B ⊗[k] W) : B ⊗[k] W ≃ₗ[k] TMod 𝓑 𝓦) _ fun _ ↦ rfl
  smul_mem := tmodGr_smul_mem

variable {𝓑 𝓦}

theorem tmk_mem {i j : ℤ} {b : B} {x : W} (hb : b ∈ 𝓑.gr i) (hx : x ∈ 𝓦.gr j) :
    tmk 𝓑 𝓦 b x ∈ (𝓦.tensor 𝓑).gr (i + j) :=
  Submodule.subset_span ⟨i, j, rfl, b, hb, x, hx, rfl⟩

/-- The differential of `𝓑 ⊗ 𝓦`. -/
noncomputable def tmodD (𝓑 : Cdga k B) (𝓦 : DGModule 𝓐 W) :
    TMod 𝓑 𝓦.toGrModule →ₗ[k] TMod 𝓑 𝓦.toGrModule :=
  (TensorProduct.map 𝓑.d .id + TensorProduct.map (sg 𝓑.gr 1) 𝓦.d : B ⊗[k] W →ₗ[k] B ⊗[k] W)

omit [IsScalarTower k A W] in
theorem tmodD_tmk (𝓦 : DGModule 𝓐 W) {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (x : W) :
    tmodD 𝓑 𝓦 (tmk 𝓑 𝓦.toGrModule b x) =
      tmk 𝓑 𝓦.toGrModule (𝓑.d b) x + i.negOnePow • tmk 𝓑 𝓦.toGrModule b (𝓦.d x) := by
  have h : tmodD 𝓑 𝓦 (tmk 𝓑 𝓦.toGrModule b x) =
      tmk 𝓑 𝓦.toGrModule (𝓑.d b) x + tmk 𝓑 𝓦.toGrModule (sg 𝓑.gr 1 b) (𝓦.d x) := rfl
  rw [h, sg_apply hb, one_mul, tmk_units_smul_left]

omit [IsScalarTower k A W] in
theorem tmodD_mem (𝓦 : DGModule 𝓐 W) {i : ℤ} {x : TMod 𝓑 𝓦.toGrModule}
    (hx : x ∈ tmodGr 𝓑 𝓦.toGrModule i) : tmodD 𝓑 𝓦 x ∈ tmodGr 𝓑 𝓦.toGrModule (i + 1) := by
  refine map_mem_of_mem_tmodGr _ _ (fun i₁ i₂ hi b hb x hx ↦ ?_) hx
  rw [tmodD_tmk 𝓦 hb]
  exact add_mem (tmk_mem_tmodGr (by omega) (𝓑.d_mem hb) hx)
    (units_smul_mem _ _ (tmk_mem_tmodGr (by omega) hb (𝓦.d_mem hx)))

theorem tmodD_smul (𝓦 : DGModule 𝓐 W) {i : ℤ} {t : TAlg 𝓑 𝓐} (ht : t ∈ tensorGr 𝓑 𝓐 i)
    (y : TMod 𝓑 𝓦.toGrModule) :
    tmodD 𝓑 𝓦 (t • y) = tensorD 𝓑 𝓐 t • y + i.negOnePow • t • tmodD 𝓑 𝓦 y := by
  refine eq_of_mem_tensorGr (((tensorSmulL 𝓑 𝓦.toGrModule).compr₂ (tmodD 𝓑 𝓦)).flip y)
    ((tensorSmulL 𝓑 𝓦.toGrModule).flip y ∘ₗ tensorD 𝓑 𝓐 +
      i.negOnePow • (tensorSmulL 𝓑 𝓦.toGrModule).flip (tmodD 𝓑 𝓦 y))
    (fun i₁ i₂ hi b hb a ha ↦ ?_) ht
  refine LinearMap.congr_fun (f := tmodD 𝓑 𝓦 ∘ₗ tensorSmulL 𝓑 𝓦.toGrModule (tm 𝓑 𝓐 b a))
    (g := tensorSmulL 𝓑 𝓦.toGrModule (tensorD 𝓑 𝓐 (tm 𝓑 𝓐 b a)) +
      i.negOnePow • tensorSmulL 𝓑 𝓦.toGrModule (tm 𝓑 𝓐 b a) ∘ₗ tmodD 𝓑 𝓦)
    (tmk_ext fun j₁ j₂ b' hb' x hx ↦ ?_) y
  subst hi
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [tensorD_tm hb, tmodD_tmk 𝓦 hb', map_add, LinearMap.add_apply, map_add, map_units_smul,
    map_units_smul, LinearMap.smul_apply]
  simp only [tensorSmulL_apply]
  rw [tm_smul_tmk ha hb', map_units_smul, tmodD_tmk 𝓦 (SetLike.GradedMul.mul_mem hb hb'),
    𝓑.d_mul hb, 𝓦.d_smul ha, tm_smul_tmk ha hb', tm_smul_tmk (𝓐.d_mem ha) hb',
    tm_smul_tmk ha (𝓑.d_mem hb'), tm_smul_tmk ha hb']
  simp only [map_add, LinearMap.add_apply, tmk_units_smul_left, tmk_units_smul_right, smul_add,
    negOnePow_smul_smul]
  rw [show (i₂ * j₁ + i₁).negOnePow = (i₁ + i₂ + i₂ * (j₁ + 1)).negOnePow by sign,
    show (i₂ * j₁ + (i₁ + j₁)).negOnePow = (i₁ + (i₂ + 1) * j₁).negOnePow by sign,
    show (i₂ * j₁ + (i₁ + j₁ + i₂)).negOnePow = (i₁ + i₂ + (j₁ + i₂ * j₁)).negOnePow by sign]
  abel

omit [IsScalarTower k A W] in
theorem tmodD_tmodD (𝓦 : DGModule 𝓐 W) (x : TMod 𝓑 𝓦.toGrModule) :
    tmodD 𝓑 𝓦 (tmodD 𝓑 𝓦 x) = 0 := by
  refine LinearMap.congr_fun (f := tmodD 𝓑 𝓦 ∘ₗ tmodD 𝓑 𝓦) (g := 0)
    (tmk_ext fun i j b hb a ha ↦ ?_) x
  rw [LinearMap.comp_apply, tmodD_tmk 𝓦 hb, map_add, map_units_smul, tmodD_tmk 𝓦 (𝓑.d_mem hb),
    tmodD_tmk 𝓦 hb, 𝓑.d_d, 𝓦.d_d, map_zero, map_zero, smul_zero, LinearMap.zero_apply,
    Int.negOnePow_succ, Units.neg_smul]
  simp

/-- The dg module `𝓑 ⊗ 𝓦`, with the differential `d (b ⊗ x) = d b ⊗ x + (-1) ^ |b| b ⊗ d x`. -/
@[reducible]
noncomputable def DGModule.tensor (𝓑 : Cdga k B) (𝓦 : DGModule 𝓐 W) :
    DGModule (𝓑.tensor 𝓐) (TMod 𝓑 𝓦.toGrModule) where
  toGrModule := 𝓦.toGrModule.tensor 𝓑
  d := (TensorProduct.map 𝓑.d .id + TensorProduct.map (sg 𝓑.gr 1) 𝓦.d : B ⊗[k] W →ₗ[k] B ⊗[k] W)
  d_mem := tmodD_mem 𝓦
  d_smul := tmodD_smul 𝓦
  d_d := tmodD_tmodD 𝓦

theorem tensor_d_tmk (𝓦 : DGModule 𝓐 W) {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (x : W) :
    (𝓦.tensor 𝓑).d (tmk 𝓑 𝓦.toGrModule b x) =
      tmk 𝓑 𝓦.toGrModule (𝓑.d b) x + i.negOnePow • tmk 𝓑 𝓦.toGrModule b (𝓦.d x) :=
  tmodD_tmk 𝓦 hb x

theorem tmk_one_mem {j : ℤ} {x : W} (hx : x ∈ 𝓦.gr j) : tmk 𝓑 𝓦 1 x ∈ (𝓦.tensor 𝓑).gr j :=
  tmk_mem_tmodGr (zero_add j) SetLike.GradedOne.one_mem hx

variable (𝓑) in
/-- The map `b ⊗ x ↦ b ⊗ p x` as a linear map over `k`. -/
noncomputable def lmapAux {𝓜 : GrModule 𝓐 M} (p : W →ₗ[A] M) : TMod 𝓑 𝓦 →ₗ[k] TMod 𝓑 𝓜 :=
  (LinearMap.lTensor B (p.restrictScalars k) : B ⊗[k] W →ₗ[k] B ⊗[k] M)

theorem lmapAux_tmk {𝓜 : GrModule 𝓐 M} (p : W →ₗ[A] M) (b : B) (x : W) :
    lmapAux 𝓑 (𝓦 := 𝓦) (𝓜 := 𝓜) p (tmk 𝓑 𝓦 b x) = tmk 𝓑 𝓜 b (p x) := rfl

theorem lmapAux_smul {𝓜 : GrModule 𝓐 M} (p : W →ₗ[A] M) (t : TAlg 𝓑 𝓐) (y : TMod 𝓑 𝓦) :
    lmapAux 𝓑 (𝓦 := 𝓦) (𝓜 := 𝓜) p (t • y) = t • lmapAux 𝓑 p y := by
  have h : (tensorSmulL 𝓑 𝓦).compr₂ (lmapAux 𝓑 (𝓦 := 𝓦) (𝓜 := 𝓜) p) =
      (tensorSmulL 𝓑 𝓜).compl₂ (lmapAux 𝓑 p) :=
    tm_tmk_ext fun i j i' j' b hb a ha b' hb' x hx ↦ by
      rw [LinearMap.compr₂_apply, LinearMap.compl₂_apply, tensorSmulL_apply, tensorSmulL_apply,
        lmapAux_tmk, tm_smul_tmk ha hb', tm_smul_tmk ha hb', map_units_smul, lmapAux_tmk, map_smul]
  exact LinearMap.congr_fun (LinearMap.congr_fun h t) y

variable (𝓑) in
/-- The linear map `b ⊗ x ↦ b ⊗ p x`, for a linear map `p` over the graded algebra. -/
noncomputable def lmap {𝓜 : GrModule 𝓐 M} (p : W →ₗ[A] M) :
    TMod 𝓑 𝓦 →ₗ[TAlg 𝓑 𝓐] TMod 𝓑 𝓜 where
  toFun := (LinearMap.lTensor B (p.restrictScalars k) : B ⊗[k] W →ₗ[k] B ⊗[k] M)
  map_add' := map_add _
  map_smul' := lmapAux_smul p

theorem lmap_tmk {𝓜 : GrModule 𝓐 M} (p : W →ₗ[A] M) (b : B) (x : W) :
    lmap 𝓑 (𝓦 := 𝓦) (𝓜 := 𝓜) p (tmk 𝓑 𝓦 b x) = tmk 𝓑 𝓜 b (p x) := rfl

variable (𝓦) in
/-- The linear map `b ⊗ x ↦ φ b ⊗ x`, for a homomorphism `φ` of the algebras of parameters. -/
noncomputable def bmap {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑') : TMod 𝓑 𝓦 →ₗ[k] TMod 𝓑' 𝓦 :=
  (LinearMap.rTensor W φ.toAlgHom.toLinearMap : B ⊗[k] W →ₗ[k] B' ⊗[k] W)

omit [IsScalarTower k A W] in
theorem bmap_tmk {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑') (b : B) (x : W) :
    bmap 𝓦 φ (tmk 𝓑 𝓦 b x) = tmk 𝓑' 𝓦 (φ.toAlgHom b) x := rfl

theorem bmap_mem {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑') (i : ℤ) (x : TMod 𝓑 𝓦)
    (hx : x ∈ (𝓦.tensor 𝓑).gr i) : bmap 𝓦 φ x ∈ (𝓦.tensor 𝓑').gr i :=
  map_mem_of_mem_tmodGr (bmap 𝓦 φ) (tmodGr 𝓑' 𝓦 i) (fun _ _ hij b hb x hx ↦ by
    rw [bmap_tmk]; exact tmk_mem_tmodGr hij (φ.map_mem hb) hx) hx

theorem bmap_smul {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑') (a : TAlg 𝓑 𝓐) (x : TMod 𝓑 𝓦) :
    bmap 𝓦 φ (a • x) = (φ.tensor 𝓐).toAlgHom a • bmap 𝓦 φ x := by
  have h : (tensorSmulL 𝓑 𝓦).compr₂ (bmap 𝓦 φ) =
      (tensorSmulL 𝓑' 𝓦 ∘ₗ algHomLin (φ.tensor 𝓐).toAlgHom).compl₂ (bmap 𝓦 φ) :=
    tm_tmk_ext fun i j i' j' b hb a ha b' hb' x hx ↦ by
      change bmap 𝓦 φ (tm 𝓑 𝓐 b a • tmk 𝓑 𝓦 b' x) =
        (φ.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 b a) • bmap 𝓦 φ (tmk 𝓑 𝓦 b' x)
      rw [φ.tensor_tm, bmap_tmk, tm_smul_tmk ha hb', tm_smul_tmk ha (φ.map_mem hb'),
        map_units_smul, bmap_tmk, map_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) x

theorem bmap_d {𝓑' : Cdga k B'} (𝓦 : DGModule 𝓐 W) (φ : CdgaHom 𝓑 𝓑')
    (x : TMod 𝓑 𝓦.toGrModule) :
    bmap 𝓦.toGrModule φ ((𝓦.tensor 𝓑).d x) = (𝓦.tensor 𝓑').d (bmap 𝓦.toGrModule φ x) := by
  refine LinearMap.congr_fun (f := bmap 𝓦.toGrModule φ ∘ₗ tmodD 𝓑 𝓦)
    (g := tmodD 𝓑' 𝓦 ∘ₗ bmap 𝓦.toGrModule φ) (tmk_ext fun i j b hb x hx ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tmodD_tmk 𝓦 hb, map_add, map_units_smul,
    bmap_tmk, bmap_tmk, bmap_tmk, tmodD_tmk 𝓦 (φ.map_mem hb), φ.map_d]

omit [IsScalarTower k A W] in
theorem bmap_id (x : TMod 𝓑 𝓦) : bmap 𝓦 (.id 𝓑) x = x :=
  LinearMap.congr_fun (f := bmap 𝓦 (.id 𝓑)) (g := .id) (tmk_ext fun _ _ _ _ _ _ ↦ rfl) x

omit [IsScalarTower k A W] in
theorem bmap_comp {𝓑' : Cdga k B'} {𝓑'' : Cdga k B''} (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑')
    (x : TMod 𝓑 𝓦) : bmap 𝓦 (ψ.comp φ) x = bmap 𝓦 ψ (bmap 𝓦 φ x) :=
  LinearMap.congr_fun (f := bmap 𝓦 (ψ.comp φ)) (g := bmap 𝓦 ψ ∘ₗ bmap 𝓦 φ)
    (tmk_ext fun _ _ _ _ _ _ ↦ rfl) x

theorem lmap_mem {𝓜 : GrModule 𝓐 M} (p : W →ₗ[A] M) (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (i : ℤ)
    (x : TMod 𝓑 𝓦) (hx : x ∈ (𝓦.tensor 𝓑).gr i) :
    lmap 𝓑 (𝓦 := 𝓦) (𝓜 := 𝓜) p x ∈ (𝓜.tensor 𝓑).gr i :=
  map_mem_of_mem_tmodGr (lmapAux 𝓑 p) (tmodGr 𝓑 𝓜 i) (fun _ j hij b hb x hx ↦ by
    rw [lmapAux_tmk]; exact tmk_mem_tmodGr hij hb (hp j x hx)) hx

theorem lmap_bmap {𝓑' : Cdga k B'} {𝓜 : GrModule 𝓐 M} (φ : CdgaHom 𝓑 𝓑') (p : W →ₗ[A] M)
    (x : TMod 𝓑 𝓦) :
    lmap 𝓑' (𝓜 := 𝓜) p (bmap 𝓦 φ x) = bmap 𝓜 φ (lmap 𝓑 p x) :=
  LinearMap.congr_fun (f := lmapAux 𝓑' (𝓜 := 𝓜) p ∘ₗ bmap 𝓦 φ)
    (g := bmap 𝓜 φ ∘ₗ lmapAux 𝓑 p) (tmk_ext fun _ _ _ _ _ _ ↦ rfl) x

theorem lmap_d {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M} (p : W →ₗ[A] M)
    (hd : ∀ x, p (𝓦.d x) = 𝓜.d (p x)) (x : TMod 𝓑 𝓦.toGrModule) :
    lmap 𝓑 (𝓜 := 𝓜.toGrModule) p ((𝓦.tensor 𝓑).d x) = (𝓜.tensor 𝓑).d (lmap 𝓑 p x) := by
  refine LinearMap.congr_fun (f := lmapAux 𝓑 (𝓜 := 𝓜.toGrModule) p ∘ₗ tmodD 𝓑 𝓦)
    (g := tmodD 𝓑 𝓜 ∘ₗ lmapAux 𝓑 p) (tmk_ext fun i j b hb x hx ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tmodD_tmk 𝓦 hb, map_add, map_units_smul,
    lmapAux_tmk, lmapAux_tmk, lmapAux_tmk, tmodD_tmk 𝓜 hb, hd]

end Mod

end HolFol
