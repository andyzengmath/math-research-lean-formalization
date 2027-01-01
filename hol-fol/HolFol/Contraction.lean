module

public import HolFol.CochainCdga

/-!
# The contraction of cochains with a letter

Let `𝓦` be a graded module, and let `z` be an element of `𝓦` of degree `i`. The contraction with `z`
sends a multilinear cochain `φ` to the cochain `c ↦ φ (z c)`. It is a derivation of degree `i` of
the algebra of multilinear cochains which acts from the right. For a vector field `z` this is, up to
sign, the contraction of differential forms with `z`.

* `HolFol.CEAlg.contract`: the contraction with `z`.
* `HolFol.CEAlg.contract_mul`: the Leibniz rule.
* `HolFol.CEAlg.contract_d`: the contraction commutes with the Chevalley–Eilenberg differential if
  all brackets with `z` and all values of the anchors on words with the letter `z` are zero.

Let `ψ` be a homomorphism of graded algebras, let `θ` be a derivation of degree `-1` along `ψ` which
acts from the right, and let `α` be an element of degree one with `α * α = 0`. Then
`a ↦ ψ a + θ a * α` is a homomorphism of graded algebras.

* `HolFol.CdgaHom.twistAlgHom`: this homomorphism.
* `HolFol.CdgaHom.twist`: if `ψ` and `θ` commute with the differentials and `α` is closed, then it
  is a homomorphism of dg algebras.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct CEAlg

/-! ### The contraction of cochains with a letter -/

section Contraction

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A} [AddCommGroup W]
  [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W} {n m i : ℤ} {z : W}

/-- The Leibniz rule for the contraction of a product of cochains with a letter `z` of
degree `i`. -/
theorem curry_cup (hz : z ∈ 𝓦.gr i) (m : ℤ) (φ ψ : GSym 𝓦.gr →ₗ[k] A) :
    curry (cup m φ ψ) z =
      cup (m + i) φ (curry ψ z) + (m * i).negOnePow • cup m (curry φ z) ψ := by
  refine LinearMap.ext fun c ↦ ?_
  have h : (LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (GSym.gr 𝓦.gr) m) ψ) ∘ₗ comulStep z =
      LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (GSym.gr 𝓦.gr) (m + i)) (curry ψ z) +
        (m * i).negOnePow • (LinearMap.mul' k A ∘ₗ
          TensorProduct.map (curry φ z ∘ₗ sg (GSym.gr 𝓦.gr) m) ψ) := by
    refine TensorProduct.ext' fun u v ↦ ?_
    rw [LinearMap.comp_apply, comulStep_tmul hz, map_add, LinearMap.add_apply, LinearMap.smul_apply]
    change φ (sg (GSym.gr 𝓦.gr) m (ι 𝓦.gr z * u)) * ψ v +
        φ (sg (GSym.gr 𝓦.gr) m (sg (GSym.gr 𝓦.gr) i u)) * ψ (ι 𝓦.gr z * v) =
      φ (sg (GSym.gr 𝓦.gr) (m + i) u) * ψ (ι 𝓦.gr z * v) +
        (m * i).negOnePow • (φ (ι 𝓦.gr z * sg (GSym.gr 𝓦.gr) m u) * ψ v)
    rw [sg_sg, sg_ι_mul hz, map_units_smul, smul_mul_assoc, add_comm]
  have h' := LinearMap.congr_fun h (comul c)
  rw [LinearMap.comp_apply, ← comul_ι_mul] at h'
  exact h'

namespace CEAlg

/-- **The contraction of cochains with a letter.** Let `z` be an element of `𝓦` of degree `i`. The
contraction with `z` sends a cochain `φ` of degree `n` to the cochain `c ↦ φ (z c)` of degree
`n + i`. -/
noncomputable def contract (hz : z ∈ 𝓦.gr i) : CEAlg 𝓦 →ₗ[k] CEAlg 𝓦 :=
  CEAlg.lift fun n ↦ ofCochain (n + i) ∘ₗ
    { toFun := fun φ ↦ ⟨curry (φ : GSym 𝓦.gr →ₗ[k] A) z, isHomog_curry φ.2.1 hz, φ.2.2.curry hz⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

theorem contract_ofCochain (hz : z ∈ 𝓦.gr i) (φ : cochains 𝓦 n) :
    contract hz (ofCochain n φ) = ofCochain (n + i)
      ⟨curry (φ : GSym 𝓦.gr →ₗ[k] A) z, isHomog_curry φ.2.1 hz, φ.2.2.curry hz⟩ :=
  lift_ofCochain _ φ

/-- The contraction with a letter of degree `i` has degree `i`. -/
theorem isHomog_contract (hz : z ∈ 𝓦.gr i) :
    IsHomog (CEAlg.gr 𝓦) (CEAlg.gr 𝓦) i (contract hz) := by
  rintro n _ ⟨φ, rfl⟩
  rw [contract_ofCochain]
  exact ofCochain_mem_gr _

/-- **The Leibniz rule for the contraction.** The sign belongs to a derivation which acts from the
right. -/
theorem contract_mul (hz : z ∈ 𝓦.gr i) (x : CEAlg 𝓦) {y : CEAlg 𝓦} (hy : y ∈ CEAlg.gr 𝓦 m) :
    contract hz (x * y) = x * contract hz y + (m * i).negOnePow • (contract hz x * y) := by
  obtain ⟨ψ, rfl⟩ := hy
  induction x using CEAlg.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul, zero_mul, smul_zero, add_zero]
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, add_mul, map_add, add_mul, smul_add]
    abel
  | ofCochain n φ =>
    rw [ofCochain_mul_ofCochain, contract_ofCochain, contract_ofCochain, contract_ofCochain,
      ofCochain_mul_ofCochain, ofCochain_mul_ofCochain, ← ofCochain_units_smul]
    refine ofCochain_eq_add (add_assoc n m i).symm (by ring) ?_
    rw [coe_units_smul_cochains]
    exact curry_cup hz m φ ψ

/-- **The contraction with a central element commutes with the differential.** Let `z` be a letter
such that all brackets with `z` and all values of the anchors on words with the letter `z` are
zero. Then the contraction with `z` commutes with the Chevalley–Eilenberg differential. -/
theorem contract_d (s : PreLInfAlgebroid 𝓦) (hz : z ∈ 𝓦.gr i) (hq : ∀ c, s.q (ι 𝓦.gr z * c) = 0)
    (hQ : ∀ a c, s.Q a (ι 𝓦.gr z * c) = 0) (x : CEAlg 𝓦) :
    contract hz (CEAlg.d s x) = CEAlg.d s (contract hz x) := by
  refine LinearMap.congr_fun (f := contract hz ∘ₗ CEAlg.d s) (g := CEAlg.d s ∘ₗ contract hz)
    (CEAlg.hom_ext fun n φ ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, CEAlg.d_ofCochain, contract_ofCochain,
    contract_ofCochain, CEAlg.d_ofCochain]
  refine ofCochain_congr (add_right_comm n 1 i) (LinearMap.ext fun c ↦ ?_)
  have h₁ : s.Q.compl₂ (mulι z) = 0 := LinearMap.ext₂ hQ
  have h₂ : curry s.q z = 0 := LinearMap.ext hq
  change s.ceD n φ (ι 𝓦.gr z * c) = s.ceD (n + i) (curry φ z) c
  have h₃ : ins (φ : GSym 𝓦.gr →ₗ[k] A) (0 : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) c = 0 :=
    LinearMap.congr_fun (f := TensorProduct.lift _) (g := 0) (TensorProduct.ext' fun _ _ ↦ rfl) _
  rw [PreLInfAlgebroid.ceD_apply, PreLInfAlgebroid.ceD_apply, ins_ι_mul φ.2.1 s.Q hz,
    coder_ι_mul s.isHomog_q hz, h₁, h₂, LinearMap.zero_comp, h₃, coder_zero, LinearMap.zero_apply,
    smul_zero, add_zero, zero_add, map_units_smul, negOnePow_smul_smul, one_mul, GSym.curry_apply]

end CEAlg

end Contraction

/-! ### The twist of a homomorphism by an element of degree one -/

section Twist

variable {k A C : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring C] [Algebra k C]
  {𝓐 : Cdga k A} {𝓒 : Cdga k C}

/-- **The twist of a homomorphism by an element of degree one.** Let `ψ` be a homomorphism of
algebras from `𝓐` to `𝓒` which preserves the degrees. Let `θ` be a linear map of degree `-1` with
the Leibniz rule `θ (a b) = ψ a * θ b + (-1) ^ |b| θ a * ψ b`. Let `α` be an element of degree one
with `α * α = 0`. Then `a ↦ ψ a + θ a * α` is a homomorphism of algebras. -/
noncomputable def CdgaHom.twistAlgHom (ψ : A →ₐ[k] C) (hψ : ∀ i, ∀ a ∈ 𝓐.gr i, ψ a ∈ 𝓒.gr i)
    (θ : A →ₗ[k] C) (hθ : IsHomog 𝓐.gr 𝓒.gr (-1) θ)
    (hmul : ∀ a, ∀ m, ∀ b ∈ 𝓐.gr m, θ (a * b) = ψ a * θ b + m.negOnePow • (θ a * ψ b))
    {α : C} (hα : α ∈ 𝓒.gr 1) (hαα : α * α = 0) : A →ₐ[k] C :=
  .ofLinearMap (ψ.toLinearMap + LinearMap.mulRight k α ∘ₗ θ)
    (by
      have h := hmul 1 0 1 SetLike.GradedOne.one_mem
      rw [mul_one, map_one ψ, one_mul, mul_one, Int.negOnePow_zero, one_smul, left_eq_add] at h
      change ψ 1 + θ 1 * α = 1
      rw [h, zero_mul, add_zero, map_one ψ])
    fun a b ↦ by
      change ψ (a * b) + θ (a * b) * α = (ψ a + θ a * α) * (ψ b + θ b * α)
      induction b using Decomposition.inductionOn 𝓐.gr with
      | zero => simp
      | add b b' hb hb' =>
        rw [mul_add, map_add, map_add, add_mul, add_add_add_comm, hb, hb', map_add, map_add,
          add_mul (θ b), ← mul_add, add_add_add_comm]
      | @homogeneous m b =>
        obtain ⟨b, hb⟩ := b
        have h₁ : α * ψ b = m.negOnePow • (ψ b * α) := by
          rw [𝓒.comm hα (hψ m b hb), one_mul]
        have h₂ : θ a * α * (θ b * α) = 0 := by
          rw [mul_assoc, ← mul_assoc α, 𝓒.comm hα (hθ m b hb), smul_mul_assoc, mul_assoc (θ b), hαα,
            mul_zero, smul_zero, mul_zero]
        change ψ (a * b) + θ (a * b) * α = (ψ a + θ a * α) * (ψ b + θ b * α)
        rw [hmul a m b hb, map_mul ψ, mul_add (_ + _), add_mul _ _ (ψ b), add_mul _ _ (θ b * α), h₂,
          add_zero, mul_assoc (θ a) α, h₁, mul_smul_comm, add_mul, smul_mul_assoc,
          mul_assoc _ (θ b), mul_assoc (θ a)]
        abel

section Apply

variable {ψ : A →ₐ[k] C} {hψ : ∀ i, ∀ a ∈ 𝓐.gr i, ψ a ∈ 𝓒.gr i} {θ : A →ₗ[k] C}
  (hθ : IsHomog 𝓐.gr 𝓒.gr (-1) θ)
  {hmul : ∀ a, ∀ m, ∀ b ∈ 𝓐.gr m, θ (a * b) = ψ a * θ b + m.negOnePow • (θ a * ψ b)}
  {α : C} (hα : α ∈ 𝓒.gr 1) {hαα : α * α = 0}

theorem CdgaHom.twistAlgHom_apply (a : A) :
    twistAlgHom ψ hψ θ hθ hmul hα hαα a = ψ a + θ a * α := rfl

/-- The twist preserves the degrees. -/
theorem CdgaHom.twistAlgHom_mem {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) :
    twistAlgHom ψ hψ θ hθ hmul hα hαα a ∈ 𝓒.gr i := by
  refine add_mem (hψ i a ha) ?_
  have h := SetLike.mul_mem_graded (hθ i a ha) hα
  rwa [neg_add_cancel_right] at h

end Apply

/-- **The twist of a homomorphism of dg algebras by a closed element.** Let `ψ` be a homomorphism of
dg algebras from `𝓐` to `𝓒`. Let `θ` be a linear map of degree `-1` which commutes with the
differentials and satisfies the Leibniz rule `θ (a b) = ψ a * θ b + (-1) ^ |b| θ a * ψ b`. Let `α`
be a closed element of degree one with `α * α = 0`. Then `a ↦ ψ a + θ a * α` is a homomorphism of dg
algebras. -/
noncomputable def CdgaHom.twist (ψ : CdgaHom 𝓐 𝓒) (θ : A →ₗ[k] C)
    (hθ : IsHomog 𝓐.gr 𝓒.gr (-1) θ)
    (hmul : ∀ a, ∀ m, ∀ b ∈ 𝓐.gr m,
      θ (a * b) = ψ.toAlgHom a * θ b + m.negOnePow • (θ a * ψ.toAlgHom b))
    (hd : ∀ a, θ (𝓐.d a) = 𝓒.d (θ a)) {α : C} (hα : α ∈ 𝓒.gr 1) (hdα : 𝓒.d α = 0)
    (hαα : α * α = 0) : CdgaHom 𝓐 𝓒 where
  toAlgHom := twistAlgHom ψ.toAlgHom (fun _ _ ↦ ψ.map_mem) θ hθ hmul hα hαα
  map_mem := twistAlgHom_mem hθ hα
  map_d := LinearMap.congr_fun
    (f := (ψ.toAlgHom.toLinearMap + LinearMap.mulRight k α ∘ₗ θ) ∘ₗ 𝓐.d)
    (g := 𝓒.d ∘ₗ (ψ.toAlgHom.toLinearMap + LinearMap.mulRight k α ∘ₗ θ)) <|
      hom_ext_of_mem (𝒲 := 𝓐.gr) fun i a ha ↦ by
        change ψ.toAlgHom (𝓐.d a) + θ (𝓐.d a) * α = 𝓒.d (ψ.toAlgHom a + θ a * α)
        rw [map_add, 𝓒.d_mul (hθ i a ha), hdα, mul_zero, smul_zero, add_zero, hd, ψ.map_d]

theorem CdgaHom.twist_apply (ψ : CdgaHom 𝓐 𝓒) (θ : A →ₗ[k] C) (hθ hmul hd)
    {α : C} (hα : α ∈ 𝓒.gr 1) (hdα : 𝓒.d α = 0) (hαα : α * α = 0) (a : A) :
    (ψ.twist θ hθ hmul hd hα hdα hαα).toAlgHom a = ψ.toAlgHom a + θ a * α := rfl

end Twist

/-- The square of an element of degree one of a commutative dg algebra over a field of
characteristic zero is zero. -/
theorem Cdga.mul_self_eq_zero {k C : Type*} [Field k] [CharZero k] [Ring C] [Algebra k C]
    (𝓒 : Cdga k C) {α : C} (hα : α ∈ 𝓒.gr 1) : α * α = 0 := by
  have h := 𝓒.comm hα hα
  rw [mul_one, Int.negOnePow_one, Units.neg_smul, one_smul] at h
  have h' : (2 : k) • (α * α) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact ((IsUnit.mk0 (2 : k) two_ne_zero).smul_eq_zero).1 h'

end HolFol
