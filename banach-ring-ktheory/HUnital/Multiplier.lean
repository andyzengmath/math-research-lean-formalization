module

public import HUnital.Insertion

/-!
# Ideals with invariant multipliers

This file contains the algebraic part of Theorem 3.2 of the paper *Coarse stabilization and negative
classes for singular foliations*, label `thm:flat-factorization`.

In the paper `D` is the convolution algebra `C_c^∞(G)` of a Hausdorff Lie groupoid `G` over `M`, and
`J` is the ideal of functions which are flat on the restriction of `G` to a closed invariant subset
`Z` of `M`. Two inputs of the proof are hypotheses here.

* The factorization of Francis, which the paper cites: every finite subset of `D` lies in a right
  ideal `D₀` with elements `f₁, …, f_N` of `D` and right `D`-linear maps `Φ₁, …, Φ_N : D₀ → D` such
  that `x = ∑ᵢ fᵢ Φᵢ(x)`.
* The properties of the multiplication `T` by `h = ρ ∘ t`, where `ρ` is an invariant function on `M`
  which is flat on `Z` and positive elsewhere. The paper shows that `T` maps `D` to `J`, that it is
  injective on `J`, and that `(T b) d = T (b d)` and `(T f) (T g) = T (T (f g))`. The theorem in the
  paper assumes that for every finite subset of `J` there is such a function `ρ` for which all
  elements of the subset have the form `T (T b)` with `b ∈ J`.
-/

@[expose] public section

open scoped TensorProduct

namespace HUnital

/-- **Theorem 3.2**, algebraic part. Let `J` be a right ideal of `D`, given as a subalgebra. Suppose
that `D` has the factorizations of Francis (`hD`), and that for every finite subset `P` of `J` there
is a linear map `T : D → D` with the properties of the multiplication by an invariant function
(`hT`) such that every element of `P` is `T (T b)` for some `b ∈ J`. Then `J` is H-unital. -/
theorem isHUnital_of_multiplier {k : Type*} [Field k] {D : Type*} [NonUnitalRing D] [Module k D]
    [IsScalarTower k D D] [SMulCommClass k D D] (J : NonUnitalSubalgebra k D)
    (hJ : ∀ x ∈ J, ∀ d, x * d ∈ J)
    (hD : ∀ s : Finset D, ∃ (D₀ : Submodule k D) (hD₀ : ∀ x ∈ D₀, ∀ d, x * d ∈ D₀) (N : ℕ)
      (f : Fin N → D) (Φ : Fin N → D₀ →ₗ[k] D), (s : Set D) ⊆ D₀ ∧
      (∀ i (x : D₀) (d : D), Φ i ⟨x * d, hD₀ x x.2 d⟩ = Φ i x * d) ∧
      ∀ x : D₀, ∑ i, f i * Φ i x = x)
    (hT : ∀ P : Finset D, (P : Set D) ⊆ J → ∃ T : D →ₗ[k] D, (∀ u, T u ∈ J) ∧
      (∀ b d, T b * d = T (b * d)) ∧ (∀ f g, T f * T g = T (T (f * g))) ∧
      (∀ x ∈ J, T x = 0 → x = 0) ∧ ∀ p ∈ P, ∃ b ∈ J, T (T b) = p) :
    IsHUnital k J := by
  classical
  refine isHUnital_of_splitting fun s ↦ ?_
  obtain ⟨T, hTJ, hTmul, hTT, hTinj, hP⟩ := hT (s.image (↑)) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact y.2)
  choose! b hbJ hb using hP
  obtain ⟨D₀, hD₀, N, f, Φ, hs, hΦ, hf⟩ := hD ((s.image (↑)).image b)
  -- `T` with values in `J`, and `T ∘ T` on `D₀ ∩ J`
  let T' : D →ₗ[k] J := T.codRestrict J.toSubmodule hTJ
  let L : ↥(D₀ ⊓ J.toSubmodule) →ₗ[k] J := T' ∘ₗ T ∘ₗ (D₀ ⊓ J.toSubmodule).subtype
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx ↦ Subtype.ext ?_
    exact hTinj _ x.2.2 (hTinj _ (hTJ _) (congrArg Subtype.val hx))
  let e := LinearEquiv.ofInjective L hL
  have he (x : ↥(D₀ ⊓ J.toSubmodule)) (d : D) : x.1 * d ∈ D₀ ⊓ J.toSubmodule :=
    ⟨hD₀ _ x.2.1 d, hJ _ x.2.2 d⟩
  have hLmul (x : ↥(D₀ ⊓ J.toSubmodule)) (d : J) : L x * d = L ⟨x.1 * d, he x d⟩ := by
    refine Subtype.ext ?_
    change T (T x) * (d : D) = T (T (x * d))
    rw [hTmul, hTmul]
  refine ⟨LinearMap.range L, ?_, (∑ i, TensorProduct.mk k J J (T' (f i)) ∘ₗ T' ∘ₗ Φ i ∘ₗ
    Submodule.inclusion inf_le_left) ∘ₗ e.symm.toLinearMap, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ d
    exact ⟨_, (hLmul x d).symm⟩
  · intro y hy
    have hy' : (y : D) ∈ s.image (↑) := Finset.mem_image_of_mem _ hy
    exact ⟨⟨b y, hs (Finset.mem_coe.2 (Finset.mem_image_of_mem b hy')), hbJ _ hy'⟩,
      Subtype.ext (hb _ hy')⟩
  · intro y d
    obtain ⟨x, rfl⟩ := e.surjective y
    have h₁ : (⟨(e x : J) * d, ⟨_, (hLmul x d).symm⟩⟩ : LinearMap.range L) = e ⟨x.1 * d, he x d⟩ :=
      Subtype.ext (hLmul x d)
    rw [h₁]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.sum_apply, map_sum, TensorProduct.mk_apply, LinearMap.lTensor_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Subtype.ext ?_)
    change T (Φ i ⟨x.1 * d, _⟩) = T (Φ i ⟨x.1, _⟩) * (d : D)
    rw [hTmul, ← hΦ]
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    refine Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.sum_apply, map_sum, TensorProduct.mk_apply, LinearMap.mul'_apply]
    rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ i, T (f i) * T (Φ i ⟨x.1, x.2.1⟩) = T (T x)
    simp_rw [hTT, ← map_sum]
    rw [hf]

end HUnital
