module

public import HolFol.Tensor
public import HolFol.Composition

/-!
# Scalar extension of `L∞`-algebroids

Let `𝓑` be a graded-commutative dg algebra of parameters.

* `HolFol.LInfAlgebroid.tensor` is the scalar extension `𝓑 ⊗ ℓ` of an `L∞`-algebroid. Its brackets
  are multilinear over `𝓑`, except that the unary bracket contains the differential of `𝓑`.
* `HolFol.StructOver` is the set of `L∞`-algebroids on `𝓑 ⊗ 𝓦` whose unary bracket is the
  differential of `𝓑 ⊗ 𝓦` and for which `1 ⊗ p` is a strict morphism to `𝓑 ⊗ ℓ`. For the polynomial
  forms `𝓑` on a simplex these are the simplices of the simplicial set of structures in Theorem
  `thm:adapted-independence`.
* `HolFol.HomOver` is the set of `L∞`-morphisms `F : 𝓑 ⊗ s → 𝓑 ⊗ s'` over `𝓑 ⊗ 𝓜`, that is, with
  `(1 ⊗ p') ∘ F = 1 ⊗ p`. If `p` and `p'` are strict morphisms to `ℓ`, these are the morphisms over
  `𝓑 ⊗ ℓ`, and they give the simplicial set of comparisons.

Both sets are functorial for homomorphisms of the algebra of parameters.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A B B' B'' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] [Ring B''] [Algebra k B'']
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {𝓑'' : Cdga k B''}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

section Words

variable (𝓑) (𝓦 : GrModule 𝓐 W)

/-- The map of words `x y ⋯ ↦ (1 ⊗ x) (1 ⊗ y) ⋯`. -/
noncomputable def incS : GSym 𝓦.gr →ₐ[k] GSym (𝓦.tensor 𝓑).gr :=
  GSym.map (tmk 𝓑 𝓦 1) fun _ _ hx ↦ tmk_one_mem hx

variable {𝓑} in
/-- The map of words induced by a homomorphism of the algebras of parameters. -/
noncomputable def bmapS (φ : CdgaHom 𝓑 𝓑') :
    GSym (𝓦.tensor 𝓑).gr →ₐ[k] GSym (𝓦.tensor 𝓑').gr :=
  GSym.map (bmap 𝓦 φ) (bmap_mem φ)

end Words

/-!
### Extension of the scalars

The namespace `HolFol.ParamExt` contains the auxiliary results. A map on the words of `𝓑 ⊗ 𝓦` which
is linear over the parameters `𝓑` (`ParLin`) is determined by its values on the words of `𝓦`, and it
exists for all values (`parExt`). The unary bracket and the anchor are not linear over `𝓑`, but the
additional terms do not depend on the structure (`BLeib`). Therefore two structures can be compared
on the words of `𝓦` (`bracket_ext`, `anchor_ext`), and the brackets and the anchor of `𝓑 ⊗ ℓ` are
constructed from their values on the words of `𝓦` (`exists_bracket`, `exists_anchor`).
-/

namespace ParamExt

/-! ### Signs and elements of the tensor products -/

section Elements

theorem act_units_smul {R N : Type*} [Ring R] [AddCommGroup N] [Module R N] (a : R) (u : ℤˣ)
    (n : N) : a • u • n = u • a • n := by
  induction u using units_cases with
  | h => simp only [one_smul]
  | h' => simp only [Units.neg_smul, one_smul, smul_neg]

theorem units_smul_tmul {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (u : ℤˣ) (x : X) (y : Y) : (u • x) ⊗ₜ[k] y = u • (x ⊗ₜ[k] y) := by
  induction u using units_cases with
  | h => simp only [one_smul]
  | h' => simp only [Units.neg_smul, one_smul, TensorProduct.neg_tmul]

theorem tmul_units_smul {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (u : ℤˣ) (x : X) (y : Y) : x ⊗ₜ[k] (u • y) = u • (x ⊗ₜ[k] y) := by
  induction u using units_cases with
  | h => simp only [one_smul]
  | h' => simp only [Units.neg_smul, one_smul, TensorProduct.tmul_neg]

theorem one_mem_gr (𝓐 : Cdga k A) : (1 : A) ∈ 𝓐.gr 0 := SetLike.GradedOne.one_mem

theorem mul_mem_gr {i j : ℤ} {a a' : A} (ha : a ∈ 𝓐.gr i) (ha' : a' ∈ 𝓐.gr j) :
    a * a' ∈ 𝓐.gr (i + j) := SetLike.GradedMul.mul_mem ha ha'

theorem tm_one_mul_tm (b b' : B) (a : A) : tm 𝓑 𝓐 b 1 * tm 𝓑 𝓐 b' a = tm 𝓑 𝓐 (b * b') a := by
  induction b' using Decomposition.inductionOn 𝓑.gr with
  | zero => simp
  | homogeneous b' =>
    rw [tm_mul_tm (one_mem_gr 𝓐) b'.2, zero_mul, Int.negOnePow_zero, one_smul, one_mul]
  | add b₁ b₂ h h' => simp only [map_add, LinearMap.add_apply, mul_add, h, h']

theorem tm_one_mul_one_tm (b : B) (a : A) : tm 𝓑 𝓐 b 1 * tm 𝓑 𝓐 1 a = tm 𝓑 𝓐 b a := by
  rw [tm_one_mul_tm, mul_one]

theorem one_tm_mul_tm_one {i j : ℤ} {a : A} {b : B} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓑.gr j) :
    tm 𝓑 𝓐 1 a * tm 𝓑 𝓐 b 1 = (i * j).negOnePow • (tm 𝓑 𝓐 b 1 * tm 𝓑 𝓐 1 a) := by
  rw [tm_mul_tm ha hb, tm_one_mul_one_tm, one_mul, mul_one]

theorem tm_one_mem {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) : tm 𝓑 𝓐 b 1 ∈ (𝓑.tensor 𝓐).gr i := by
  have h := tm_mem hb (one_mem_gr 𝓐)
  rwa [add_zero] at h

theorem one_tm_mem {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) : tm 𝓑 𝓐 1 a ∈ (𝓑.tensor 𝓐).gr i := by
  have h := tm_mem (one_mem_gr 𝓑) ha
  rwa [zero_add] at h

theorem tensor_d_tm_one (b : B) : (𝓑.tensor 𝓐).d (tm 𝓑 𝓐 b 1) = tm 𝓑 𝓐 (𝓑.d b) 1 := by
  induction b using Decomposition.inductionOn 𝓑.gr with
  | zero => simp
  | homogeneous b => rw [tensor_d_tm b.2, Cdga.d_one, map_zero, smul_zero, add_zero]
  | add b₁ b₂ h h' => simp only [map_add, LinearMap.add_apply, h, h']

/-- Induction for the homogeneous elements of `𝓑 ⊗ 𝓐`. -/
theorem tensor_alg_induction {m : ℤ} {p : TAlg 𝓑 𝓐 → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : k) x, p x → p (r • x))
    (tm : ∀ i j, i + j = m → ∀ b ∈ 𝓑.gr i, ∀ a ∈ 𝓐.gr j, p (tm 𝓑 𝓐 b a)) {x : TAlg 𝓑 𝓐}
    (hx : x ∈ (𝓑.tensor 𝓐).gr m) : p x := by
  have hx' : x ∈ Submodule.span k
    {x | ∃ i j, i + j = m ∧ ∃ b ∈ 𝓑.gr i, ∃ a ∈ 𝓐.gr j, x = HolFol.tm 𝓑 𝓐 b a} := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | zero => exact zero
  | add x y _ _ h h' => exact add x y h h'
  | smul r x _ h => exact smul r x h
  | mem x h =>
    obtain ⟨i, j, hij, b, hb, a, ha, rfl⟩ := h
    exact tm i j hij b hb a ha

variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M}

/-- Induction for the homogeneous elements of `𝓑 ⊗ 𝓦`. -/
theorem tensor_mod_induction {m : ℤ} {p : TMod 𝓑 𝓦 → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : k) x, p x → p (r • x))
    (tmk : ∀ i j, i + j = m → ∀ b ∈ 𝓑.gr i, ∀ x ∈ 𝓦.gr j, p (tmk 𝓑 𝓦 b x)) {y : TMod 𝓑 𝓦}
    (hy : y ∈ (𝓦.tensor 𝓑).gr m) : p y := by
  have hy' : y ∈ Submodule.span k
    {y | ∃ i j, i + j = m ∧ ∃ b ∈ 𝓑.gr i, ∃ x ∈ 𝓦.gr j, y = HolFol.tmk 𝓑 𝓦 b x} := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | zero => exact zero
  | add x y _ _ h h' => exact add x y h h'
  | smul r x _ h => exact smul r x h
  | mem x h =>
    obtain ⟨i, j, hij, b, hb, a, ha, rfl⟩ := h
    exact tmk i j hij b hb a ha

theorem tm_one_smul_tmk (b b' : B) (x : W) :
    tm 𝓑 𝓐 b 1 • tmk 𝓑 𝓦 b' x = tmk 𝓑 𝓦 (b * b') x := by
  induction b' using Decomposition.inductionOn 𝓑.gr with
  | zero => simp
  | homogeneous b' =>
    rw [tm_smul_tmk (one_mem_gr 𝓐) b'.2, zero_mul, Int.negOnePow_zero, one_smul, one_smul]
  | add b₁ b₂ h h' => simp only [map_add, LinearMap.add_apply, mul_add, smul_add, h, h']

theorem tm_one_smul_one_tmk (b : B) (x : W) :
    tm 𝓑 𝓐 b 1 • tmk 𝓑 𝓦 1 x = tmk 𝓑 𝓦 b x := by
  rw [tm_one_smul_tmk, mul_one]

theorem one_tm_smul_tmk {i j : ℤ} {a : A} {b : B} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓑.gr j) (x : W) :
    tm 𝓑 𝓐 1 a • tmk 𝓑 𝓦 b x = (i * j).negOnePow • tmk 𝓑 𝓦 b (a • x) := by
  rw [tm_smul_tmk ha hb, one_mul]

/-- The map `x ↦ 1 ⊗ x` is linear over the map `a ↦ 1 ⊗ a`. -/
theorem one_tm_smul_one_tmk (a : A) (x : W) :
    tm 𝓑 𝓐 1 a • tmk 𝓑 𝓦 1 x = tmk 𝓑 𝓦 1 (a • x) := by
  induction a using Decomposition.inductionOn 𝓐.gr with
  | zero => rw [map_zero, zero_smul, map_zero]; exact zero_smul (TAlg 𝓑 𝓐) (tmk 𝓑 𝓦 1 x)
  | homogeneous a =>
    rw [one_tm_smul_tmk a.2 (one_mem_gr 𝓑), mul_zero, Int.negOnePow_zero, one_smul]
  | add a₁ a₂ h h' => simp only [map_add, add_smul, h, h']

/-- The two factors of `𝓑 ⊗ 𝓐` commute with the Koszul sign. -/
theorem one_tm_smul_tm_one {N : Type*} [AddCommGroup N] [Module (TAlg 𝓑 𝓐) N] {i j : ℤ} {a : A}
    {b : B} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓑.gr j) (n : N) :
    tm 𝓑 𝓐 1 a • tm 𝓑 𝓐 b 1 • n = (i * j).negOnePow • tm 𝓑 𝓐 b 1 • tm 𝓑 𝓐 1 a • n := by
  rw [smul_smul, one_tm_mul_tm_one ha hb, smul_assoc, mul_smul]

theorem incS_ι (x : W) : incS 𝓑 𝓦 (ι 𝓦.gr x) = ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) := map_ι _ _ x

/-- The image of a word with first letter `x`. -/
theorem incS_ι_mul (x : W) (c : GSym 𝓦.gr) :
    incS 𝓑 𝓦 (ι 𝓦.gr x * c) = ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * incS 𝓑 𝓦 c := by
  rw [map_mul, incS_ι]

theorem incS_sg (m : ℤ) (c : GSym 𝓦.gr) :
    incS 𝓑 𝓦 (sg (GSym.gr 𝓦.gr) m c) = sg (GSym.gr (𝓦.tensor 𝓑).gr) m (incS 𝓑 𝓦 c) :=
  map_sg _ _ m c

end Elements

/-! ### Maps which are linear over the parameters -/

section ParLin

variable {𝓦 : GrModule 𝓐 W} {N : Type*} [AddCommGroup N] [Module k N]
variable {ρ : B →ₗ[k] Module.End k N} {m : ℤ}

/-- The map `f` of degree `m` on the words of `𝓑 ⊗ 𝓦` is linear over the parameters `𝓑`, which act
on the target by `ρ`. -/
def ParLin (ρ : B →ₗ[k] Module.End k N) (m : ℤ) (f : GSym (𝓦.tensor 𝓑).gr →ₗ[k] N) : Prop :=
  ∀ ⦃i b⦄, b ∈ 𝓑.gr i → ∀ x c, f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x) * c) =
    (m * i).negOnePow • ρ b (f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * c))

variable {f g : GSym (𝓦.tensor 𝓑).gr →ₗ[k] N}

theorem ParLin.curry (hf : ParLin ρ m f) {j : ℤ} {y : TMod 𝓑 𝓦} (hy : y ∈ (𝓦.tensor 𝓑).gr j) :
    ParLin ρ (m + j) (GSym.curry f y) := by
  intro i b hb x c
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x x' h h' => simp only [map_add, add_mul, h, h', smul_add]
  | @homogeneous l x =>
    rw [GSym.curry_apply, GSym.curry_apply, ← mul_assoc, ← mul_assoc, ι_mul_ι hy (tmk_mem hb x.2),
      ι_mul_ι hy (tmk_one_mem x.2), smul_mul_assoc, smul_mul_assoc, map_units_smul, map_units_smul,
      map_units_smul, mul_assoc, mul_assoc, hf hb, negOnePow_smul_smul, negOnePow_smul_smul]
    congr 1
    koszul_sign

/-- A map which is linear over the parameters vanishes if it vanishes on the words of `𝓦`. -/
theorem ParLin.eq_zero (hf : ParLin ρ m f) (h : ∀ c, f (incS 𝓑 𝓦 c) = 0) : f = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using GSym.induction generalizing m f with
  | one => simpa using h 1
  | add c c' hc hc' => rw [map_add, hc hf h, hc' hf h, map_add]
  | smul r c hc => rw [map_smul, hc hf h, map_smul]
  | mul i y hy z ih =>
    have key : f ∘ₗ (mulι (𝒲 := (𝓦.tensor 𝓑).gr)).flip z = 0 := tmk_ext fun i j b hb x hx ↦ by
      change f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x) * z) = 0
      rw [hf hb, ← GSym.curry_apply, ih (hf.curry (tmk_one_mem hx)) fun c ↦ ?_,
        LinearMap.zero_apply, map_zero, smul_zero]
      rw [GSym.curry_apply, ← incS_ι_mul]
      exact h _
    exact LinearMap.congr_fun key y

/-- Two maps which satisfy the same inhomogeneous rule for the parameters agree if they agree on the
words of `𝓦`. -/
theorem eq_of_parLin {E : B → W → GSym (𝓦.tensor 𝓑).gr → N}
    (hf : ∀ i, ∀ b ∈ 𝓑.gr i, ∀ x c, f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x) * c) =
      (m * i).negOnePow • ρ b (f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * c)) + E b x c)
    (hg : ∀ i, ∀ b ∈ 𝓑.gr i, ∀ x c, g (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x) * c) =
      (m * i).negOnePow • ρ b (g (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * c)) + E b x c)
    (h : ∀ c, f (incS 𝓑 𝓦 c) = g (incS 𝓑 𝓦 c)) : f = g := by
  have hfg : ParLin ρ m (f - g) := fun i b hb x c ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hf i b hb, hg i b hb, add_sub_add_right_eq_sub,
      map_sub, smul_sub]
  exact sub_eq_zero.1 (hfg.eq_zero fun c ↦ by rw [LinearMap.sub_apply, h, sub_self])

theorem ParLin.ext (hf : ParLin ρ m f) (hg : ParLin ρ m g)
    (h : ∀ c, f (incS 𝓑 𝓦 c) = g (incS 𝓑 𝓦 c)) : f = g :=
  eq_of_parLin (E := fun _ _ _ ↦ 0) (fun i b hb x c ↦ by rw [hf hb, add_zero])
    (fun i b hb x c ↦ by rw [hg hb, add_zero]) h

theorem ParLin.add (hf : ParLin ρ m f) (hg : ParLin ρ m g) : ParLin ρ m (f + g) :=
  fun i b hb x c ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf hb, hg hb, map_add, smul_add]

theorem ParLin.units_smul (hf : ParLin ρ m f) (u : ℤˣ) : ParLin ρ m (u • f) :=
  fun i b hb x c ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf hb, map_units_smul, smul_comm]

theorem ParLin.congr {m' : ℤ} (hf : ParLin ρ m f) (h : Even (m - m')) : ParLin ρ m' f :=
  fun i b hb x c ↦ by
    rw [hf hb, negOnePow_congr (a := m * i) (b := m' * i) (by rw [← sub_mul]; exact h.mul_right i)]

end ParLin

/-! ### The extension of a map from the words of `𝓦` to the words of `𝓑 ⊗ 𝓦` -/

section Word

variable {𝓦 : GrModule 𝓐 W}

variable (𝓑 𝓦) in
/-- The action of a letter `b ⊗ x` on `𝓑 ⊗ GSym 𝓦`. -/
noncomputable def wordStep : TMod 𝓑 𝓦 →ₗ[k] Module.End k (B ⊗[k] GSym 𝓦.gr) :=
  (TensorProduct.lift ((LinearMap.mul k (Module.End k (B ⊗[k] GSym 𝓦.gr)) ∘ₗ
    LinearMap.rTensorHom (GSym 𝓦.gr) ∘ₗ LinearMap.mul k B).compl₂ (signMul 𝓑.gr)) :
      B ⊗[k] W →ₗ[k] Module.End k (B ⊗[k] GSym 𝓦.gr))

omit [IsScalarTower k A W] in
theorem wordStep_tmul (b : B) {j r : ℤ} {x : W} (hx : x ∈ 𝓦.gr j) {β : B} (hβ : β ∈ 𝓑.gr r)
    (c : GSym 𝓦.gr) :
    wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x) (β ⊗ₜ c) = (j * r).negOnePow • ((b * β) ⊗ₜ (ι 𝓦.gr x * c)) := by
  change LinearMap.rTensor (GSym 𝓦.gr) (LinearMap.mul k B b) (signMul 𝓑.gr x (β ⊗ₜ c)) = _
  rw [signMul_tmul hx, sg_apply hβ, units_smul_tmul, map_units_smul]
  rfl

omit [IsScalarTower k A W] in
theorem wordStep_comm_tmul {s t s' t' r : ℤ} {b b' β : B} {x x' : W} (hb : b ∈ 𝓑.gr s)
    (hx : x ∈ 𝓦.gr t) (hb' : b' ∈ 𝓑.gr s') (hx' : x' ∈ 𝓦.gr t') (hβ : β ∈ 𝓑.gr r)
    (c : GSym 𝓦.gr) :
    wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x) (wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b' x') (β ⊗ₜ c)) =
      ((s + t) * (s' + t')).negOnePow •
        wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b' x') (wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x) (β ⊗ₜ c)) := by
  rw [wordStep_tmul b' hx' hβ, wordStep_tmul b hx hβ, map_units_smul, map_units_smul,
    wordStep_tmul b hx (mul_mem_gr hb' hβ), wordStep_tmul b' hx' (mul_mem_gr hb hβ),
    ← mul_assoc b, ← mul_assoc b', ← mul_assoc (ι 𝓦.gr x), ← mul_assoc (ι 𝓦.gr x'),
    𝓑.comm hb hb', ι_mul_ι hx hx', smul_mul_assoc, smul_mul_assoc, units_smul_tmul,
    tmul_units_smul, negOnePow_smul_smul, negOnePow_smul_smul, negOnePow_smul_smul,
    negOnePow_smul_smul, negOnePow_smul_smul]
  refine congrArg (· • _) ?_
  koszul_sign

omit [IsScalarTower k A W] in
theorem wordStep_comm_tmk {s t s' t' : ℤ} {b b' : B} {x x' : W} (hb : b ∈ 𝓑.gr s)
    (hx : x ∈ 𝓦.gr t) (hb' : b' ∈ 𝓑.gr s') (hx' : x' ∈ 𝓦.gr t') :
    wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x) * wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b' x') =
      ((s + t) * (s' + t')).negOnePow •
        (wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b' x') * wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x)) :=
  tensor_ext 𝓑.gr fun _ _ hβ c ↦ wordStep_comm_tmul hb hx hb' hx' hβ c

theorem wordStep_comm {i j : ℤ} {y y' : TMod 𝓑 𝓦} (hy : y ∈ (𝓦.tensor 𝓑).gr i)
    (hy' : y' ∈ (𝓦.tensor 𝓑).gr j) :
    wordStep 𝓑 𝓦 y * wordStep 𝓑 𝓦 y' = (i * j).negOnePow • (wordStep 𝓑 𝓦 y' * wordStep 𝓑 𝓦 y) := by
  refine tensor_mod_induction (p := fun y ↦ wordStep 𝓑 𝓦 y * wordStep 𝓑 𝓦 y' =
    (i * j).negOnePow • (wordStep 𝓑 𝓦 y' * wordStep 𝓑 𝓦 y))
    (by rw [map_zero, zero_mul, mul_zero, smul_zero])
    (fun x y h h' ↦ by rw [map_add, add_mul, mul_add, smul_add, h, h'])
    (fun r x h ↦ by rw [map_smul, smul_mul_assoc, mul_smul_comm, h, smul_comm r]) ?_ hy
  intro s t hst b hb x hx
  refine tensor_mod_induction (p := fun y' ↦ wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x) * wordStep 𝓑 𝓦 y' =
    (i * j).negOnePow • (wordStep 𝓑 𝓦 y' * wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x)))
    (by rw [map_zero, zero_mul, mul_zero, smul_zero])
    (fun x y h h' ↦ by rw [map_add, add_mul, mul_add, smul_add, h, h'])
    (fun r x h ↦ by rw [map_smul, smul_mul_assoc, mul_smul_comm, h, smul_comm r]) ?_ hy'
  intro s' t' hst' b' hb' x' hx'
  subst hst hst'
  exact wordStep_comm_tmk hb hx hb' hx'

variable (𝓑 𝓦) in
/-- The map from the words of `𝓑 ⊗ 𝓦` to `𝓑 ⊗ GSym 𝓦` which collects the coefficients. -/
noncomputable def word : GSym (𝓦.tensor 𝓑).gr →ₗ[k] B ⊗[k] GSym 𝓦.gr :=
  recOn (wordStep 𝓑 𝓦) (fun _ _ _ hx _ hy ↦ wordStep_comm hx hy) (1 ⊗ₜ 1)

theorem word_one : word 𝓑 𝓦 1 = 1 ⊗ₜ 1 := recOn_one _ _ _

theorem word_ι_mul (y : TMod 𝓑 𝓦) (z : GSym (𝓦.tensor 𝓑).gr) :
    word 𝓑 𝓦 (ι (𝓦.tensor 𝓑).gr y * z) = wordStep 𝓑 𝓦 y (word 𝓑 𝓦 z) := recOn_ι_mul _ _ _ y z

theorem word_incS (c : GSym 𝓦.gr) : word 𝓑 𝓦 (incS 𝓑 𝓦 c) = 1 ⊗ₜ c := by
  refine LinearMap.congr_fun (f := word 𝓑 𝓦 ∘ₗ (incS 𝓑 𝓦).toLinearMap)
    (g := TensorProduct.mk k B (GSym 𝓦.gr) 1) (GSym.hom_ext ?_ fun i x hx c hc ↦ ?_) c
  · simp [word_one]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, TensorProduct.mk_apply] at hc ⊢
    rw [incS_ι_mul, word_ι_mul, hc, wordStep_tmul 1 hx (one_mem_gr 𝓑), mul_zero,
      Int.negOnePow_zero, one_smul, mul_one]

variable (𝓑 𝓦) in
/-- The elements of total degree `m` of `𝓑 ⊗ GSym 𝓦`. -/
def wordGr (m : ℤ) : Submodule k (B ⊗[k] GSym 𝓦.gr) :=
  .span k {w | ∃ i j, i + j = m ∧ ∃ b ∈ 𝓑.gr i, ∃ c ∈ GSym.gr 𝓦.gr j, w = b ⊗ₜ c}

theorem wordStep_mem {i j : ℤ} {y : TMod 𝓑 𝓦} (hy : y ∈ (𝓦.tensor 𝓑).gr i) {w : B ⊗[k] GSym 𝓦.gr}
    (hw : w ∈ wordGr 𝓑 𝓦 j) : wordStep 𝓑 𝓦 y w ∈ wordGr 𝓑 𝓦 (i + j) := by
  refine tensor_mod_induction (p := fun y ↦ wordStep 𝓑 𝓦 y w ∈ wordGr 𝓑 𝓦 (i + j)) (by simp)
    (fun x y h h' ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem h h')
    (fun r x h ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h) ?_ hy
  intro s t hst b hb x hx
  induction hw using Submodule.span_induction with
  | zero => simp
  | add w w' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul r w _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  | mem w h =>
    obtain ⟨s', t', hst', β, hβ, c, hc, rfl⟩ := h
    rw [wordStep_tmul b hx hβ]
    refine units_smul_mem _ _ (Submodule.subset_span ⟨s + s', t + t', by omega, _,
      mul_mem_gr hb hβ, _, ι_mul_mem_gr hx hc, rfl⟩)

theorem word_mem {i : ℤ} {z : GSym (𝓦.tensor 𝓑).gr} (hz : z ∈ GSym.gr (𝓦.tensor 𝓑).gr i) :
    word 𝓑 𝓦 z ∈ wordGr 𝓑 𝓦 i := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    induction hl with
    | one =>
      rw [word_one]
      exact Submodule.subset_span ⟨0, 0, by simp, 1, one_mem_gr 𝓑, 1, one_mem_wt _, rfl⟩
    | cons hx _ ih =>
      rw [word_ι_mul, List.map_cons, List.sum_cons]
      exact wordStep_mem hx ih

variable {N : Type*} [AddCommGroup N] [Module k N]

/-- The extension of a map `f` on the words of `𝓦` to the words of `𝓑 ⊗ 𝓦` which is linear over the
parameters: `b ⊗ c ↦ (-1) ^ (m |b|) ρ b (f c)`. It depends linearly on `f`. -/
noncomputable def parExt (ρ : B →ₗ[k] Module.End k N) (m : ℤ) :
    (GSym 𝓦.gr →ₗ[k] N) →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] N where
  toFun f := TensorProduct.lift ((ρ ∘ₗ sg 𝓑.gr m).compl₂ f) ∘ₗ word 𝓑 𝓦
  map_add' f g := by
    rw [← LinearMap.add_comp]
    congr 1
    exact TensorProduct.ext' fun b c ↦ by simp
  map_smul' r f := by
    rw [RingHom.id_apply, ← LinearMap.smul_comp]
    congr 1
    exact TensorProduct.ext' fun b c ↦ by simp

theorem parExt_apply (ρ : B →ₗ[k] Module.End k N) (m : ℤ) (f : GSym 𝓦.gr →ₗ[k] N)
    (z : GSym (𝓦.tensor 𝓑).gr) : parExt (𝓑 := 𝓑) ρ m f z =
      TensorProduct.lift ((ρ ∘ₗ sg 𝓑.gr m).compl₂ f) (word 𝓑 𝓦 z) := rfl

omit [IsScalarTower k A W] in
theorem parExt_tmul (ρ : B →ₗ[k] Module.End k N) (m : ℤ) (f : GSym 𝓦.gr →ₗ[k] N) {r : ℤ} {β : B}
    (hβ : β ∈ 𝓑.gr r) (c : GSym 𝓦.gr) :
    TensorProduct.lift ((ρ ∘ₗ sg 𝓑.gr m).compl₂ f) (β ⊗ₜ c) = (m * r).negOnePow • ρ β (f c) := by
  rw [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply, sg_apply hβ,
    map_units_smul, LinearMap.smul_apply]

theorem parExt_incS {ρ : B →ₗ[k] Module.End k N} (hρ : ρ 1 = 1) (m : ℤ) (f : GSym 𝓦.gr →ₗ[k] N)
    (c : GSym 𝓦.gr) : parExt (𝓑 := 𝓑) ρ m f (incS 𝓑 𝓦 c) = f c := by
  rw [parExt_apply, word_incS, parExt_tmul ρ m f (one_mem_gr 𝓑), hρ, mul_zero, Int.negOnePow_zero,
    one_smul, one_apply_eq_self]

theorem parLin_parExt {ρ : B →ₗ[k] Module.End k N} (hρ : ∀ b b', ρ (b * b') = ρ b * ρ b') (m : ℤ)
    (f : GSym 𝓦.gr →ₗ[k] N) : ParLin ρ m (parExt (𝓑 := 𝓑) ρ m f) := by
  intro i b hb x z
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x x' h h' => simp only [map_add, add_mul, h, h', smul_add]
  | @homogeneous l x =>
    rw [parExt_apply, parExt_apply, word_ι_mul, word_ι_mul]
    refine LinearMap.congr_fun (f := TensorProduct.lift ((ρ ∘ₗ sg 𝓑.gr m).compl₂ f) ∘ₗ
      wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 b x)) (g := (m * i).negOnePow • (ρ b ∘ₗ
        TensorProduct.lift ((ρ ∘ₗ sg 𝓑.gr m).compl₂ f) ∘ₗ wordStep 𝓑 𝓦 (tmk 𝓑 𝓦 1 x)))
      (tensor_ext 𝓑.gr fun r β hβ c ↦ ?_) _
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      wordStep_tmul b x.2 hβ, wordStep_tmul 1 x.2 hβ, map_units_smul, map_units_smul, one_mul,
      parExt_tmul ρ m f (mul_mem_gr hb hβ), parExt_tmul ρ m f hβ, hρ, map_units_smul,
      map_units_smul, mul_apply_eq_comp]
    simp only [negOnePow_smul_smul]
    congr 1
    koszul_sign

theorem isHomog_parExt {ρ : B →ₗ[k] Module.End k N} {𝒩 : ℤ → Submodule k N}
    (h𝒩 : ∀ {i j b x}, b ∈ 𝓑.gr i → x ∈ 𝒩 j → ρ b x ∈ 𝒩 (i + j)) {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] N}
    (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩 m f) :
    IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) 𝒩 m (parExt (𝓑 := 𝓑) ρ m f) := by
  intro i z hz
  rw [parExt_apply]
  have h := word_mem hz
  generalize word 𝓑 𝓦 z = w at h
  induction h using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem w h =>
    obtain ⟨s, t, hst, β, hβ, c, hc, rfl⟩ := h
    rw [parExt_tmul ρ m f hβ]
    have := h𝒩 hβ (hf t c hc)
    rw [show s + (t + m) = i + m by omega] at this
    exact units_smul_mem _ _ this

end Word

/-! ### Modules over the tensor product -/

section Act

variable {𝓦 : GrModule 𝓐 W}
variable {N : Type*} [AddCommGroup N] [Module k N]

variable (𝓐 N) in
/-- The action of the parameters `𝓑` on a module over `𝓑' ⊗ 𝓐`, for a homomorphism `𝓑 → 𝓑'`. -/
noncomputable def parAct (φ : CdgaHom 𝓑 𝓑') [Module (TAlg 𝓑' 𝓐) N] [IsScalarTower k (TAlg 𝓑' 𝓐) N] :
    B →ₗ[k] Module.End k N :=
  (Algebra.lsmul k k N).toLinearMap ∘ₗ (tm 𝓑' 𝓐).flip 1 ∘ₗ φ.toAlgHom.toLinearMap

section

variable (φ : CdgaHom 𝓑 𝓑') [Module (TAlg 𝓑' 𝓐) N] [IsScalarTower k (TAlg 𝓑' 𝓐) N]

theorem parAct_apply (b : B) (n : N) : parAct 𝓐 N φ b n = tm 𝓑' 𝓐 (φ.toAlgHom b) 1 • n := rfl

theorem parAct_id_apply [Module (TAlg 𝓑 𝓐) N] [IsScalarTower k (TAlg 𝓑 𝓐) N] (b : B) (n : N) :
    parAct 𝓐 N (.id 𝓑) b n = tm 𝓑 𝓐 b 1 • n := rfl

theorem parAct_one : parAct 𝓐 N φ 1 = 1 := LinearMap.ext fun n ↦ by
  rw [parAct_apply, map_one φ.toAlgHom, tm_one_one, one_smul, one_apply_eq_self]

theorem parAct_mul (b b' : B) : parAct 𝓐 N φ (b * b') = parAct 𝓐 N φ b * parAct 𝓐 N φ b' :=
  LinearMap.ext fun n ↦ by
    rw [mul_apply_eq_comp, parAct_apply, parAct_apply, parAct_apply, map_mul, smul_smul,
      tm_one_mul_tm]

variable {φ} {m : ℤ} {f : GSym (𝓦.tensor 𝓑).gr →ₗ[k] N}

/-- The composition of a map which is linear over the parameters with the action of `𝓐`. -/
theorem ParLin.smul_one_tm (hf : ParLin (parAct 𝓐 N φ) m f) {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) :
    ParLin (parAct 𝓐 N φ) (m + i) (Algebra.lsmul k k N (tm 𝓑' 𝓐 1 a) ∘ₗ f) := by
  intro r b hb x c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf hb, map_units_smul, parAct_apply, parAct_apply,
    Algebra.lsmul_apply, Algebra.lsmul_apply, one_tm_smul_tm_one ha (φ.map_mem hb),
    negOnePow_smul_smul]
  congr 1
  koszul_sign

end

variable [Module (TAlg 𝓑 𝓐) N] [IsScalarTower k (TAlg 𝓑 𝓐) N] {m : ℤ}
  {f g : GSym (𝓦.tensor 𝓑).gr →ₗ[k] N}

theorem parLin_of_isLin (hf : IsLin (𝓦.tensor 𝓑) m f) : ParLin (parAct 𝓐 N (.id 𝓑)) m f := by
  intro i b hb x c
  rw [← tm_one_smul_one_tmk, hf (tm_one_mem hb)]
  rfl

/-- A map which is linear over the parameters is multilinear if it is linear over `𝓐` in a first
letter of `𝓦`. -/
theorem isLin_of_parLin (hf : ParLin (parAct 𝓐 N (.id 𝓑)) m f)
    (h : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ j, ∀ x ∈ 𝓦.gr j, ∀ c, f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 (a • x)) * c) =
      (m * i).negOnePow • tm 𝓑 𝓐 1 a • f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * c)) :
    IsLin (𝓦.tensor 𝓑) m f := by
  intro i a' ha' y c
  refine tensor_alg_induction (p := fun a' ↦ f (ι (𝓦.tensor 𝓑).gr (a' • y) * c) =
    (m * i).negOnePow • a' • f (ι (𝓦.tensor 𝓑).gr y * c)) (by simp)
    (fun x x' h h' ↦ by simp only [add_smul, map_add, add_mul, smul_add, h, h'])
    (fun r x h ↦ by
      rw [smul_assoc, map_smul, smul_mul_assoc, map_smul, h, smul_assoc, smul_comm r]) ?_ ha'
  intro s t hst b hb a ha
  refine LinearMap.congr_fun (f := f ∘ₗ (mulι (𝒲 := (𝓦.tensor 𝓑).gr)).flip c ∘ₗ
    Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b a)) (g := (m * i).negOnePow •
      (Algebra.lsmul k k N (tm 𝓑 𝓐 b a) ∘ₗ f ∘ₗ (mulι (𝒲 := (𝓦.tensor 𝓑).gr)).flip c))
    (tmk_ext fun s' t' b' hb' x hx ↦ ?_) y
  change f (ι (𝓦.tensor 𝓑).gr (tm 𝓑 𝓐 b a • tmk 𝓑 𝓦 b' x) * c) = (m * i).negOnePow •
    tm 𝓑 𝓐 b a • f (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b' x) * c)
  rw [tm_smul_tmk ha hb', map_units_smul, smul_mul_assoc, map_units_smul, hf (mul_mem_gr hb hb'),
    hf hb', h t a ha t' x hx, parAct_id_apply, parAct_id_apply, ← tm_one_mul_one_tm b a,
    mul_smul, act_units_smul, act_units_smul, act_units_smul, one_tm_smul_tm_one ha hb',
    act_units_smul, ← mul_smul (tm 𝓑 𝓐 b 1), tm_one_mul_tm]
  simp only [negOnePow_smul_smul]
  refine congrArg (· • _) ?_
  subst hst
  koszul_sign

theorem isHomog_parExt_parAct {𝒩 : ℤ → Submodule k N}
    (h𝒩 : ∀ {i j a x}, a ∈ (𝓑.tensor 𝓐).gr i → x ∈ 𝒩 j → a • x ∈ 𝒩 (i + j)) {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] N} (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩 m f) :
    IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) 𝒩 m (parExt (𝓑 := 𝓑) (parAct 𝓐 N (.id 𝓑)) m f) :=
  isHomog_parExt (fun hb hx ↦ h𝒩 (tm_one_mem hb) hx) hf

theorem isLin_parExt {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] N}
    (hf : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x c,
      f (ι 𝓦.gr (a • x) * c) = (m * i).negOnePow • tm 𝓑 𝓐 1 a • f (ι 𝓦.gr x * c)) :
    IsLin (𝓦.tensor 𝓑) m (parExt (𝓑 := 𝓑) (parAct 𝓐 N (.id 𝓑)) m f) := by
  have hg := parLin_parExt (𝓑 := 𝓑) (parAct_mul (𝓐 := 𝓐) (N := N) (.id 𝓑)) m f
  refine isLin_of_parLin hg fun i a ha j x hx ↦ ?_
  have h₁ := hg.curry (tmk_one_mem (𝓑 := 𝓑) (𝓦.smul_mem ha hx))
  have h₂ := ((hg.curry (tmk_one_mem (𝓑 := 𝓑) hx)).smul_one_tm ha).units_smul (m * i).negOnePow
  refine LinearMap.congr_fun ((h₁.congr ?_).ext h₂ fun c ↦ ?_)
  · rw [show m + (i + j) - (m + j + i) = 0 by ring]
    exact Even.zero
  · rw [GSym.curry_apply, LinearMap.smul_apply, LinearMap.comp_apply, GSym.curry_apply,
      ← incS_ι_mul, ← incS_ι_mul, parExt_incS (parAct_one _), parExt_incS (parAct_one _),
      hf i a ha, Algebra.lsmul_apply]

end Act

end ParamExt

section Words

variable {𝓦 : GrModule 𝓐 W}

theorem bmapS_incS (φ : CdgaHom 𝓑 𝓑') (c : GSym 𝓦.gr) :
    bmapS 𝓦 φ (incS 𝓑 𝓦 c) = incS 𝓑' 𝓦 c := by
  refine LinearMap.congr_fun (f := (bmapS 𝓦 φ).toLinearMap ∘ₗ (incS 𝓑 𝓦).toLinearMap)
    (g := (incS 𝓑' 𝓦).toLinearMap) (GSym.hom_ext (by simp) fun i x hx c hc ↦ ?_) c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc ⊢
  rw [ParamExt.incS_ι_mul, ParamExt.incS_ι_mul, map_mul, hc, bmapS, map_ι, bmap_tmk, map_one]

variable {N : Type*} [AddCommGroup N] [Module k N] [Module (TAlg 𝓑 𝓐) N]
  [IsScalarTower k (TAlg 𝓑 𝓐) N]

/-- A multilinear map on `𝓑 ⊗ 𝓦` is determined by its values on the words of `𝓦`. -/
theorem isLin_tensor_ext {m : ℤ} {f g : GSym (𝓦.tensor 𝓑).gr →ₗ[k] N}
    (hf : IsLin (𝓦.tensor 𝓑) m f) (hg : IsLin (𝓦.tensor 𝓑) m g)
    (h : ∀ c, f (incS 𝓑 𝓦 c) = g (incS 𝓑 𝓦 c)) : f = g :=
  (ParamExt.parLin_of_isLin hf).ext (ParamExt.parLin_of_isLin hg) h

/-- A multilinear map on `𝓦` with values in a module over `𝓑 ⊗ 𝓐` extends to `𝓑 ⊗ 𝓦`. -/
theorem exists_isLin_tensor {𝒩 : ℤ → Submodule k N}
    (h𝒩 : ∀ {i j a x}, a ∈ (𝓑.tensor 𝓐).gr i → x ∈ 𝒩 j → a • x ∈ 𝒩 (i + j)) {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] N} (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩 m f)
    (hf' : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x c,
      f (ι 𝓦.gr (a • x) * c) = (m * i).negOnePow • tm 𝓑 𝓐 1 a • f (ι 𝓦.gr x * c)) :
    ∃ g : GSym (𝓦.tensor 𝓑).gr →ₗ[k] N, IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) 𝒩 m g ∧
      IsLin (𝓦.tensor 𝓑) m g ∧ ∀ c, g (incS 𝓑 𝓦 c) = f c :=
  ⟨ParamExt.parExt (ParamExt.parAct 𝓐 N (.id 𝓑)) m f, ParamExt.isHomog_parExt_parAct h𝒩 hf,
    ParamExt.isLin_parExt hf', ParamExt.parExt_incS (ParamExt.parAct_one _) m f⟩

end Words

namespace ParamExt

/-! ### The square of the anchor -/

section AnchorSquare

variable {V : Type*} [AddCommGroup V] [Module k V] {𝒱 : ℤ → Submodule k V} [Decomposition 𝒱]
variable {X : Type*} [AddCommGroup X] [Module k X]

variable {𝓦 : GrModule 𝓐 W} {q : GSym 𝓦.gr →ₗ[k] W} {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}

/-- The square of the Chevalley–Eilenberg differential on a function `e` of degree `n`. -/
noncomputable def anchorSq (q : GSym 𝓦.gr →ₗ[k] W) (Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) (n : ℤ) (e : A) :
    GSym 𝓦.gr →ₗ[k] A :=
  ins (Q e) Q + n.negOnePow • (Q e ∘ₗ coder q)

omit [IsScalarTower k A W] in
theorem anchorSq_apply (n : ℤ) (e : A) (c : GSym 𝓦.gr) :
    anchorSq q Q n e c = ins (Q e) Q c + n.negOnePow • Q e (coder q c) := rfl

/-- The three terms of `anchorSq` in which the first letter `y` of degree `l` is in the first part
of the word, or in which it is a letter of the second part. -/
noncomputable def anchorSqTerm (q : GSym 𝓦.gr →ₗ[k] W) (Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) (n : ℤ)
    (e : A)
    (l : ℤ) (y : W) : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] A :=
  Q ∘ₗ GSym.curry (Q e) y +
    ((n + 1) * l).negOnePow • ((Q.compl₂ (mulι y) ∘ₗ sg 𝓐.gr l) ∘ₗ Q e) +
      n.negOnePow • (GSym.curry (Q e) ∘ₗ GSym.curry q y)

omit [IsScalarTower k A W] in
theorem anchorSqTerm_apply (n : ℤ) (e : A) (l : ℤ) (y : W) (u v : GSym 𝓦.gr) :
    anchorSqTerm q Q n e l y u v = Q (Q e (ι 𝓦.gr y * u)) v +
      ((n + 1) * l).negOnePow • Q (sg 𝓐.gr l (Q e u)) (ι 𝓦.gr y * v) +
        n.negOnePow • Q e (ι 𝓦.gr (q (ι 𝓦.gr y * u)) * v) := rfl

omit [IsScalarTower k A W] in
theorem anchorSq_ι_mul (hq : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 q) {n : ℤ} {e : A}
    (hQe : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (n + 1) (Q e)) {l : ℤ} {y : W} (hy : y ∈ 𝓦.gr l)
    (c : GSym 𝓦.gr) :
    anchorSq q Q n e (ι 𝓦.gr y * c) = TensorProduct.lift (anchorSqTerm q Q n e l y) (comul c) +
      (n + l).negOnePow • Q e (ι 𝓦.gr y * coder q c) := by
  have e₁ : TensorProduct.lift (anchorSqTerm q Q n e l y) =
      TensorProduct.lift (Q ∘ₗ GSym.curry (Q e) y) +
        ((n + 1) * l).negOnePow •
          TensorProduct.lift ((Q.compl₂ (mulι y) ∘ₗ sg 𝓐.gr l) ∘ₗ Q e) +
        n.negOnePow • TensorProduct.lift (GSym.curry (Q e) ∘ₗ GSym.curry q y) :=
    TensorProduct.ext' fun u v ↦ rfl
  rw [anchorSq_apply, ins_ι_mul hQe Q hy, coder_ι_mul hq hy, map_add, map_units_smul,
    apply_coder_eq_lift (Q e) (GSym.curry q y), e₁, smul_add, negOnePow_smul_smul, one_mul]
  simp only [ins, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  abel

variable (hq : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 q)
  (hQ : ∀ {i a}, a ∈ 𝓐.gr i → IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (i + 1) (Q a))
  (hQmul : ∀ {i j a b}, a ∈ 𝓐.gr i → b ∈ 𝓐.gr j → ∀ c,
    Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
  (hQlin : ∀ {j b}, b ∈ 𝓐.gr j → IsLin 𝓦 (j + 1) (Q b))
  (hleib : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr j → ∀ c, q (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • a • q (ι 𝓦.gr x * c) + Q a (sg (GSym.gr 𝓦.gr) j c) • x)

section Terms

variable {n i j r t : ℤ} {e a : A} {x : W} (he : e ∈ 𝓐.gr n) (ha : a ∈ 𝓐.gr i)
  (hx : x ∈ 𝓦.gr j) {u v : GSym 𝓦.gr} (hu : u ∈ GSym.gr 𝓦.gr r) (hv : v ∈ GSym.gr 𝓦.gr t)

include hQ hQmul hQlin he ha hx hu in
omit [IsScalarTower k A W] in
theorem anchorSq_term₁ : Q (Q e (ι 𝓦.gr (a • x) * u)) v =
    ((n + 1) * i + (n + 1 + j + r) * (i + 1)).negOnePow • (Q e (ι 𝓦.gr x * u) * Q a v) +
      (n * i).negOnePow • (a * Q (Q e (ι 𝓦.gr x * u)) v) := by
  rw [hQlin he ha x u, smul_eq_mul, map_units_smul, LinearMap.smul_apply,
    hQmul ha (hQ he _ _ (ι_mul_mem_gr hx hu)), smul_add, negOnePow_smul_smul, negOnePow_smul_smul]
  congr 2
  · koszul_sign
  · koszul_sign

include hQ hQlin he ha hu in
omit [IsScalarTower k A W] in
theorem anchorSq_term₂ :
    ((n + 1) * (i + j)).negOnePow • Q (sg 𝓐.gr (i + j) (Q e u)) (ι 𝓦.gr (a • x) * v) =
      (n * i).negOnePow • (a * ((n + 1) * j).negOnePow • Q (sg 𝓐.gr j (Q e u)) (ι 𝓦.gr x * v)) := by
  have hw := hQ he _ _ hu
  rw [sg_apply hw, sg_apply hw, map_units_smul, map_units_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, hQlin hw ha x v, smul_eq_mul, mul_smul_comm, mul_smul_comm]
  simp only [negOnePow_smul_smul]
  refine congrArg (· • _) ?_
  koszul_sign

include hQ hQlin hleib he ha hx hu in
omit [IsScalarTower k A W] in
theorem anchorSq_term₃ :
    n.negOnePow • Q e (ι 𝓦.gr (q (ι 𝓦.gr (a • x) * u)) * v) =
      (n * i).negOnePow • (a * n.negOnePow • Q e (ι 𝓦.gr (q (ι 𝓦.gr x * u)) * v)) +
        (n + j * r + (n + 1) * (r + i + 1)).negOnePow • (Q a u * Q e (ι 𝓦.gr x * v)) := by
  rw [hleib ha hx u, map_add, add_mul, map_add, map_units_smul, smul_mul_assoc, map_units_smul,
    hQlin he ha, sg_apply hu, map_units_smul, smul_assoc, map_units_smul, smul_mul_assoc,
    map_units_smul, hQlin he (hQ ha _ _ hu), smul_eq_mul, smul_eq_mul, mul_smul_comm, smul_add]
  simp only [negOnePow_smul_smul]
  congr 2
  · koszul_sign
  · koszul_sign

end Terms

include hq hQ hQmul hQlin hleib in
omit [IsScalarTower k A W] in
/-- The square of the Chevalley–Eilenberg differential of a function is multilinear, if `Q` is a
derivation and if the Leibniz rule holds. -/
theorem isLin_anchorSq {n : ℤ} {e : A} (he : e ∈ 𝓐.gr n) : IsLin 𝓦 n (anchorSq q Q n e) := by
  intro i a ha x c
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | @homogeneous j x =>
    obtain ⟨x, hx⟩ := x
    dsimp only
    have hax := 𝓦.smul_mem ha hx
    let Ψ : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] A :=
      ((n + 1) * i + (n + 1 + j) * (i + 1)).negOnePow •
        (LinearMap.mul k A ∘ₗ GSym.curry (Q e) x ∘ₗ sg (GSym.gr 𝓦.gr) (i + 1)).compl₂ (Q a)
    have hΨ : ∀ u v, Ψ u v = ((n + 1) * i + (n + 1 + j) * (i + 1)).negOnePow •
      (Q e (ι 𝓦.gr x * sg (GSym.gr 𝓦.gr) (i + 1) u) * Q a v) := fun _ _ ↦ rfl
    let Ξ : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] A := anchorSqTerm q Q n e (i + j) (a • x) -
      (n * i).negOnePow • (anchorSqTerm q Q n e j x).compr₂ (LinearMap.mulLeft k a)
    have hΞ : ∀ u v, Ξ u v = anchorSqTerm q Q n e (i + j) (a • x) u v -
      (n * i).negOnePow • (a * anchorSqTerm q Q n e j x u v) := fun _ _ ↦ rfl
    have hΨ' : ∀ {r u}, u ∈ GSym.gr 𝓦.gr r → ∀ v, Ψ u v =
        ((n + 1) * i + (n + 1 + j + r) * (i + 1)).negOnePow • (Q e (ι 𝓦.gr x * u) * Q a v) := by
      intro r u hu v
      rw [hΨ, sg_apply hu, mul_smul_comm, map_units_smul, smul_mul_assoc, negOnePow_smul_smul]
      refine congrArg (fun s : ℤ ↦ s.negOnePow • _) ?_
      ring
    have hswap := comul_comm c Ψ (Ψ - Ξ) fun r t u hu v hv ↦ by
      have hc := 𝓐.comm (hQ he _ _ (ι_mul_mem_gr hx hv)) (hQ ha _ _ hu)
      have hs : (n + j * r + (n + 1) * (r + i + 1)).negOnePow = -(r * t + ((n + 1) * i +
          (n + 1 + j + t) * (i + 1) + (j + t + (n + 1)) * (r + (i + 1)))).negOnePow := by
        rw [← Int.negOnePow_succ]
        koszul_sign
      rw [LinearMap.sub_apply, LinearMap.sub_apply, hΞ, anchorSqTerm_apply, anchorSqTerm_apply,
        anchorSq_term₁ hQ hQmul hQlin he ha hx hu, anchorSq_term₂ hQ hQlin he ha hu,
        anchorSq_term₃ hQ hQlin hleib he ha hx hu, hΨ' hu, hΨ' hv, hc, hs, mul_add a,
        mul_add a, smul_add, smul_add, Units.neg_smul, negOnePow_smul_smul, negOnePow_smul_smul]
      abel_nf
    have hsub : TensorProduct.lift (Ψ - Ξ) = TensorProduct.lift Ψ - TensorProduct.lift Ξ :=
      TensorProduct.ext' fun u v ↦ rfl
    rw [hsub, LinearMap.sub_apply, sub_eq_self] at hswap
    have hΞ' : TensorProduct.lift Ξ = TensorProduct.lift (anchorSqTerm q Q n e (i + j) (a • x)) -
        (n * i).negOnePow • (LinearMap.mulLeft k a ∘ₗ
          TensorProduct.lift (anchorSqTerm q Q n e j x)) := TensorProduct.ext' fun u v ↦ rfl
    rw [hΞ', LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply] at hswap
    rw [anchorSq_ι_mul hq (hQ he) hax, anchorSq_ι_mul hq (hQ he) hx, hswap, hQlin he ha,
      smul_eq_mul, smul_eq_mul, mul_add, smul_add, mul_smul_comm, negOnePow_smul_smul,
      negOnePow_smul_smul]
    congr 2
    koszul_sign

end AnchorSquare

/-! ### The anchor and the brackets on the scalar extension -/

section Insertion

variable {V : Type*} [AddCommGroup V] [Module k V] {𝒱 : ℤ → Submodule k V} [Decomposition 𝒱]
variable {X : Type*} [AddCommGroup X] [Module k X]

theorem ins_add_left (f g : GSym 𝒱 →ₗ[k] X) {Z : Type*} [AddCommGroup Z] [Module k Z]
    (b : X →ₗ[k] GSym 𝒱 →ₗ[k] Z) : ins (f + g) b = ins f b + ins g b := by
  rw [ins, ins, ins, ← LinearMap.add_comp]
  congr 1
  exact TensorProduct.ext' fun u v ↦ by simp

theorem ins_smul_left (r : k) (f : GSym 𝒱 →ₗ[k] X) {Z : Type*} [AddCommGroup Z] [Module k Z]
    (b : X →ₗ[k] GSym 𝒱 →ₗ[k] Z) : ins (r • f) b = r • ins f b := by
  rw [ins, ins, ← LinearMap.smul_comp]
  congr 1
  exact TensorProduct.ext' fun u v ↦ by simp

end Insertion

theorem smulCommClass_tAlg : SMulCommClass k (TAlg 𝓑 𝓐) (TAlg 𝓑 𝓐) :=
  ⟨fun r a b ↦ (Algebra.mul_smul_comm r a b).symm⟩

theorem smulCommClass_units_tAlg : SMulCommClass ℤˣ (TAlg 𝓑 𝓐) (TAlg 𝓑 𝓐) :=
  ⟨fun u a b ↦ (act_units_smul a u b).symm⟩

theorem isScalarTower_tAlg : IsScalarTower k (TAlg 𝓑 𝓐) (TAlg 𝓑 𝓐) :=
  ⟨fun r a b ↦ Algebra.smul_mul_assoc r a b⟩

attribute [local instance] smulCommClass_tAlg smulCommClass_units_tAlg isScalarTower_tAlg

section Anchor

variable {𝓦 : GrModule 𝓐 W}

omit [IsScalarTower k A W] in
/-- The Chevalley–Eilenberg differential of the constant function `1` is zero. -/
theorem anchor_one {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (hQmul : ∀ i j, ∀ a ∈ 𝓐.gr i, ∀ b ∈ 𝓐.gr j, ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c)) :
    Q 1 = 0 := LinearMap.ext fun c ↦ by
  have h := hQmul 0 0 1 (one_mem_gr 𝓐) 1 (one_mem_gr 𝓐) c
  rw [one_mul, one_mul, zero_mul, Int.negOnePow_zero, one_smul] at h
  exact left_eq_add.1 h

/-- The sign for the exchange of a homogeneous element with the value of a homogeneous map on words.
-/
theorem anchor_swap {V : Type*} [AddCommGroup V] [Module k V] {𝒱 : ℤ → Submodule k V}
    [Decomposition 𝒱] {m : ℤ} {f : GSym 𝒱 →ₗ[k] A} (hf : IsHomog (GSym.gr 𝒱) 𝓐.gr m f) {r : ℤ}
    {b : A}
    (hb : b ∈ 𝓐.gr r) (j : ℤ) (c : GSym 𝒱) : f (sg (GSym.gr 𝒱) (r + j) c) * b =
      (r * m).negOnePow • (b * f (sg (GSym.gr 𝒱) j c)) := by
  refine LinearMap.congr_fun (f := (LinearMap.mul k A).flip b ∘ₗ f ∘ₗ sg (GSym.gr 𝒱) (r + j))
    (g := (r * m).negOnePow • (LinearMap.mul k A b ∘ₗ f ∘ₗ sg (GSym.gr 𝒱) j))
    (hom_ext_of_mem (𝒲 := GSym.gr 𝒱) fun t c hc ↦ ?_) c
  change f (sg (GSym.gr 𝒱) (r + j) c) * b = (r * m).negOnePow • (b * f (sg (GSym.gr 𝒱) j c))
  rw [sg_apply hc, sg_apply hc, map_units_smul, map_units_smul, smul_mul_assoc, mul_smul_comm,
    𝓐.comm (hf _ _ hc) hb, negOnePow_smul_smul, negOnePow_smul_smul]
  refine congrArg (· • _) ?_
  koszul_sign

theorem one_tm_mul_one_tm (a a' : A) : tm 𝓑 𝓐 1 a * tm 𝓑 𝓐 1 a' = tm 𝓑 𝓐 1 (a * a') := by
  induction a using Decomposition.inductionOn 𝓐.gr with
  | zero => simp
  | homogeneous a =>
    rw [tm_mul_tm a.2 (one_mem_gr 𝓑), mul_zero, Int.negOnePow_zero, one_smul, one_mul]
  | add a b h h' => simp only [map_add, add_mul, h, h']

theorem tm_mul_tm_one_mul {i j j' : ℤ} {b b' : B} {a' : A} (hb : b ∈ 𝓑.gr i) (hb' : b' ∈ 𝓑.gr j)
    (ha' : a' ∈ 𝓐.gr j') (w : TAlg 𝓑 𝓐) : tm 𝓑 𝓐 b' a' * (tm 𝓑 𝓐 b 1 * w) =
      (j' * i + j * i).negOnePow • (tm 𝓑 𝓐 (b * b') 1 * (tm 𝓑 𝓐 1 a' * w)) := by
  rw [← mul_assoc, tm_mul_tm ha' hb, mul_one, 𝓑.comm hb' hb, map_units_smul, LinearMap.smul_apply,
    negOnePow_smul_smul, smul_mul_assoc, ← tm_one_mul_one_tm (b * b') a', mul_assoc]

theorem tm_mul_tm_one_mul' {i j : ℤ} {b b' : B} {a : A} (ha : a ∈ 𝓐.gr i) (hb' : b' ∈ 𝓑.gr j)
    (w : TAlg 𝓑 𝓐) : tm 𝓑 𝓐 b a * (tm 𝓑 𝓐 b' 1 * w) =
      (i * j).negOnePow • (tm 𝓑 𝓐 (b * b') 1 * (tm 𝓑 𝓐 1 a * w)) := by
  rw [← mul_assoc, tm_mul_tm ha hb', mul_one, smul_mul_assoc, ← tm_one_mul_one_tm (b * b') a,
    mul_assoc]

/-- The multilinear extension of the anchor of `𝓦` to the words of `𝓑 ⊗ 𝓦`. -/
theorem exists_anchor₁ (𝓑 : Cdga k B) (s : PreLInfAlgebroid 𝓦) :
    ∃ Q₁ : A →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐,
      (∀ i, ∀ a ∈ 𝓐.gr i, IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr (i + 1) (Q₁ a)) ∧
      (∀ i, ∀ a ∈ 𝓐.gr i, IsLin (𝓦.tensor 𝓑) (i + 1) (Q₁ a)) ∧
      (∀ a c, Q₁ a (incS 𝓑 𝓦 c) = tm 𝓑 𝓐 1 (s.Q a c)) ∧
      (∀ i j, ∀ a ∈ 𝓐.gr i, ∀ a' ∈ 𝓐.gr j, ∀ z, Q₁ (a * a') z =
        (j * (i + 1)).negOnePow • (tm 𝓑 𝓐 1 a' * Q₁ a z) +
          i.negOnePow • (tm 𝓑 𝓐 1 a * Q₁ a' z)) ∧ Q₁ 1 = 0 := by
  let ρ := parAct 𝓐 (TAlg 𝓑 𝓐) (.id 𝓑)
  let Q₀ : A →ₗ[k] GSym 𝓦.gr →ₗ[k] TAlg 𝓑 𝓐 := s.Q.compr₂ (tm 𝓑 𝓐 1)
  let Q₁ : A →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐 :=
    (DirectSum.toModule k ℤ (GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) fun i ↦
      parExt ρ (i + 1) ∘ₗ Q₀ ∘ₗ (𝓐.gr i).subtype) ∘ₗ (decomposeLinearEquiv 𝓐.gr).toLinearMap
  have h₀ : ∀ i, ∀ a ∈ 𝓐.gr i, Q₁ a = parExt ρ (i + 1) (Q₀ a) := fun i a ha ↦ by
    simp only [Q₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
    rw [decompose_of_mem 𝓐.gr ha, ← lof_eq_of k, toModule_lof]
    rfl
  have h₂ : ∀ i, ∀ a ∈ 𝓐.gr i, IsLin (𝓦.tensor 𝓑) (i + 1) (Q₁ a) := fun i a ha ↦ by
    rw [h₀ i a ha]
    refine isLin_parExt fun j a' ha' x c ↦ ?_
    change tm 𝓑 𝓐 1 (s.Q a (ι 𝓦.gr (a' • x) * c)) =
      _ • tm 𝓑 𝓐 1 a' • tm 𝓑 𝓐 1 (s.Q a (ι 𝓦.gr x * c))
    rw [s.isLin_Q ha ha' x c, map_units_smul, smul_eq_mul, smul_eq_mul, one_tm_mul_one_tm]
  have h₃ : ∀ a c, Q₁ a (incS 𝓑 𝓦 c) = tm 𝓑 𝓐 1 (s.Q a c) := fun a c ↦ by
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => simp
    | homogeneous a => rw [h₀ _ _ a.2, parExt_incS (parAct_one _)]; rfl
    | add a b h h' => simp only [map_add, LinearMap.add_apply, h, h']
  refine ⟨Q₁, fun i a ha ↦ ?_, h₂, h₃, fun i j a ha a' ha' ↦ ?_, ?_⟩
  · rw [h₀ i a ha]
    exact isHomog_parExt_parAct (fun h h' ↦ mul_mem_gr h h')
      fun l c hc ↦ one_tm_mem (s.isHomog_Q ha l c hc)
  · have e₁ := ((parLin_of_isLin (h₂ i a ha)).smul_one_tm ha').units_smul (j * (i + 1)).negOnePow
    have e₂ := ((parLin_of_isLin (h₂ j a' ha')).smul_one_tm ha).units_smul i.negOnePow
    have e₃ : Even (j + 1 + i - (i + 1 + j)) := by
      rw [show j + 1 + i - (i + 1 + j) = 0 by ring]; exact Even.zero
    have e₄ : Even (i + j + 1 - (i + 1 + j)) := by
      rw [show i + j + 1 - (i + 1 + j) = 0 by ring]; exact Even.zero
    refine LinearMap.congr_fun (((parLin_of_isLin (h₂ _ _ (mul_mem_gr ha ha'))).congr e₄).ext
      (e₁.add (e₂.congr e₃)) fun c ↦ ?_)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Algebra.lsmul_apply, h₃]
    rw [s.Q_mul ha ha', map_add, map_units_smul, map_units_smul, smul_eq_mul, smul_eq_mul,
      one_tm_mul_one_tm, one_tm_mul_one_tm]
  · have e : Q₀ 1 = 0 := LinearMap.ext fun c ↦ by
      change tm 𝓑 𝓐 1 (s.Q 1 c) = 0
      rw [anchor_one fun _ _ _ ha _ hb ↦ s.Q_mul ha hb, LinearMap.zero_apply, map_zero]
    rw [h₀ 0 1 (one_mem_gr 𝓐), e, map_zero]

theorem exists_anchor (𝓑 : Cdga k B) (s : PreLInfAlgebroid 𝓦) :
    ∃ Q : TAlg 𝓑 𝓐 →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐,
      (∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i,
        IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr (i + 1) (Q a)) ∧
      (∀ a, Q a 1 = (𝓑.tensor 𝓐).d a) ∧
      (∀ i j, ∀ a ∈ (𝓑.tensor 𝓐).gr i, ∀ b ∈ (𝓑.tensor 𝓐).gr j, ∀ c,
        Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c)) ∧
      (∀ j, ∀ b ∈ (𝓑.tensor 𝓐).gr j, IsLin (𝓦.tensor 𝓑) (j + 1) (Q b)) ∧
      (∀ a c, Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 c) = tm 𝓑 𝓐 1 (s.Q a c)) ∧
      ∀ b z, Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1 := by
  obtain ⟨Q₁, hh, hl, hi, hm, h1⟩ := exists_anchor₁ 𝓑 s
  let Qb : B →ₗ[k] A →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐 :=
    (tm 𝓑 𝓐 ∘ₗ 𝓑.d).compr₂ (LinearMap.smulRightₗ (counit (𝓦.tensor 𝓑).gr)) +
      (LinearMap.llcomp k (GSym (𝓦.tensor 𝓑).gr) (TAlg 𝓑 𝓐) (TAlg 𝓑 𝓐) ∘ₗ
        LinearMap.mul k (TAlg 𝓑 𝓐) ∘ₗ (tm 𝓑 𝓐).flip 1 ∘ₗ sg 𝓑.gr 1).compl₂ Q₁
  let Q : TAlg 𝓑 𝓐 →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐 :=
    TensorProduct.lift Qb ∘ₗ (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm.toLinearMap
  have hQ' : ∀ b a z, Q (tm 𝓑 𝓐 b a) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) a +
      tm 𝓑 𝓐 (sg 𝓑.gr 1 b) 1 * Q₁ a z := fun b a z ↦ by
    change TensorProduct.lift Qb ((GradedTensorProduct.of k 𝓑.gr 𝓐.gr).symm
      (GradedTensorProduct.of k 𝓑.gr 𝓐.gr (b ⊗ₜ a))) z = _
    rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
    rfl
  have hQ : ∀ i, ∀ b ∈ 𝓑.gr i, ∀ a z, Q (tm 𝓑 𝓐 b a) z =
      counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) a + i.negOnePow • (tm 𝓑 𝓐 b 1 * Q₁ a z) :=
    fun i b hb a z ↦ by
      rw [hQ', sg_apply hb, one_mul, map_units_smul, LinearMap.smul_apply, smul_mul_assoc]
  have hQι : ∀ i, ∀ b ∈ 𝓑.gr i, ∀ a y z, Q (tm 𝓑 𝓐 b a) (ι (𝓦.tensor 𝓑).gr y * z) =
      i.negOnePow • (tm 𝓑 𝓐 b 1 * Q₁ a (ι (𝓦.tensor 𝓑).gr y * z)) := fun i b hb a y z ↦ by
    rw [hQ i b hb, counit_ι_mul, zero_smul, zero_add]
  have hQ1 : ∀ a, Q a 1 = (𝓑.tensor 𝓐).d a :=
    LinearMap.congr_fun (f := Q.flip 1) (g := (𝓑.tensor 𝓐).d) (tm_ext fun i j b hb a ha ↦ by
      have e := hi a 1
      rw [map_one, s.Q_one] at e
      rw [LinearMap.flip_apply, hQ i b hb, counit_one, one_smul, e, tm_one_mul_one_tm,
        tensor_d_tm hb])
  refine ⟨Q, fun m a ha ↦ ?_, hQ1, fun i j a ha b hb ↦ ?_, fun m a' ha' ↦ ?_, fun a c ↦ ?_,
    fun b z ↦ ?_⟩
  · refine tensor_alg_induction (p := fun a ↦ IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr
      (m + 1) (Q a)) (by rw [map_zero]; exact isHomog_zero _)
      (fun x y h h' ↦ by rw [map_add]; exact h.add h')
      (fun r x h ↦ by rw [map_smul]; exact h.smul r) (fun i j hij b hb a ha l z hz ↦ ?_) ha
    rw [hQ i b hb]
    refine add_mem ?_ (units_smul_mem _ _ ?_)
    · have := counit_smul_mem hz (tm_mem (𝓑.d_mem hb) ha)
      rwa [show l + (i + 1 + j) = l + (m + 1) by omega] at this
    · have := mul_mem_gr (tm_one_mem hb) (hh j a ha l z hz)
      rwa [show i + (l + (j + 1)) = l + (m + 1) by omega] at this
  · have key : ∀ y c, Q (a * b) (ι (𝓦.tensor 𝓑).gr y * c) =
        (j * (i + 1)).negOnePow • (b * Q a (ι (𝓦.tensor 𝓑).gr y * c)) +
          i.negOnePow • (a * Q b (ι (𝓦.tensor 𝓑).gr y * c)) := by
      intro y c
      refine tensor_alg_induction (p := fun a ↦ Q (a * b) (ι (𝓦.tensor 𝓑).gr y * c) =
        (j * (i + 1)).negOnePow • (b * Q a (ι (𝓦.tensor 𝓑).gr y * c)) +
          i.negOnePow • (a * Q b (ι (𝓦.tensor 𝓑).gr y * c))) (by simp)
        (fun x y h h' ↦ by
          simp only [add_mul, map_add, LinearMap.add_apply, mul_add, smul_add, h, h']; abel)
        (fun r x h ↦ by
          rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, h, map_smul, LinearMap.smul_apply,
            mul_smul_comm, smul_mul_assoc, smul_add, smul_comm r, smul_comm r]) ?_ ha
      intro i₁ i₂ hi' β hβ α hα
      refine tensor_alg_induction (p := fun b ↦ Q (tm 𝓑 𝓐 β α * b) (ι (𝓦.tensor 𝓑).gr y * c) =
        (j * (i + 1)).negOnePow • (b * Q (tm 𝓑 𝓐 β α) (ι (𝓦.tensor 𝓑).gr y * c)) +
          i.negOnePow • (tm 𝓑 𝓐 β α * Q b (ι (𝓦.tensor 𝓑).gr y * c))) (by simp)
        (fun x y h h' ↦ by
          simp only [add_mul, map_add, LinearMap.add_apply, mul_add, smul_add, h, h']; abel)
        (fun r x h ↦ by
          rw [mul_smul_comm, map_smul, LinearMap.smul_apply, h, map_smul, LinearMap.smul_apply,
            mul_smul_comm, smul_mul_assoc, smul_add, smul_comm r, smul_comm r]) ?_ hb
      intro j₁ j₂ hj' β' hβ' α' hα'
      subst hi' hj'
      rw [tm_mul_tm hα hβ', map_units_smul, LinearMap.smul_apply, hQι _ _ (mul_mem_gr hβ hβ'),
        hQι _ _ hβ, hQι _ _ hβ', hm _ _ _ hα _ hα', mul_smul_comm, mul_smul_comm,
        tm_mul_tm_one_mul hβ hβ' hα', tm_mul_tm_one_mul' hα hβ', mul_add, mul_smul_comm,
        mul_smul_comm, smul_add, smul_add]
      simp only [negOnePow_smul_smul]
      congr 2
      · koszul_sign
      · koszul_sign
    refine LinearMap.congr_fun (f := Q (a * b)) (g := (j * (i + 1)).negOnePow •
      (LinearMap.mul k (TAlg 𝓑 𝓐) b ∘ₗ Q a) + i.negOnePow •
        (LinearMap.mul k (TAlg 𝓑 𝓐) a ∘ₗ Q b)) (GSym.hom_ext ?_ fun l y _ c _ ↦ key y c)
    change Q (a * b) 1 = (j * (i + 1)).negOnePow • (b * Q a 1) + i.negOnePow • (a * Q b 1)
    rw [hQ1, hQ1, hQ1, (𝓑.tensor 𝓐).d_mul ha, (𝓑.tensor 𝓐).comm ((𝓑.tensor 𝓐).d_mem ha) hb,
      mul_comm j]
  · refine tensor_alg_induction (p := fun a' ↦ IsLin (𝓦.tensor 𝓑) (m + 1) (Q a'))
      (fun i a ha x c ↦ by simp)
      (fun x y h h' i a ha w c ↦ by
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h ha, h' ha, smul_add, smul_add])
      (fun r x h i a ha w c ↦ by
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h ha, smul_comm a r,
          smul_comm r]) ?_ ha'
    intro i j hij b hb a ha r a' ha' y c
    rw [hQι i b hb, hQι i b hb, hl j a ha ha', smul_eq_mul, smul_eq_mul, mul_smul_comm,
      mul_smul_comm, ← mul_assoc, ← mul_assoc, (𝓑.tensor 𝓐).comm (tm_one_mem hb) ha',
      smul_mul_assoc]
    simp only [negOnePow_smul_smul]
    refine congrArg (· • _) ?_
    subst hij
    koszul_sign
  · rw [hQ 0 1 (one_mem_gr 𝓑), Cdga.d_one, map_zero, LinearMap.zero_apply, smul_zero, zero_add,
      Int.negOnePow_zero, one_smul, tm_one_one, one_mul, hi]
  · rw [hQ', h1, LinearMap.zero_apply, mul_zero, add_zero]

end Anchor

section Bracket

variable {𝓦 : GrModule 𝓐 W}

/-- The part of arity one of a word of `𝓦`. -/
theorem incS_letter (c : GSym 𝓦.gr) :
    letter (𝓦.tensor 𝓑).gr (incS 𝓑 𝓦 c) = tmk 𝓑 𝓦 1 (letter 𝓦.gr c) := letter_map _ c

variable (𝓑 𝓦) in
/-- The part `d b ⊗ x` of the differential of `𝓑 ⊗ 𝓦`. -/
noncomputable def parD : TMod 𝓑 𝓦 →ₗ[k] TMod 𝓑 𝓦 :=
  (TensorProduct.map 𝓑.d .id : B ⊗[k] W →ₗ[k] B ⊗[k] W)

omit [IsScalarTower k A W] in
theorem parD_tmk (b : B) (x : W) : parD 𝓑 𝓦 (tmk 𝓑 𝓦 b x) = tmk 𝓑 𝓦 (𝓑.d b) x := rfl

theorem parD_mem {i : ℤ} {y : TMod 𝓑 𝓦} (hy : y ∈ (𝓦.tensor 𝓑).gr i) :
    parD 𝓑 𝓦 y ∈ (𝓦.tensor 𝓑).gr (i + 1) := by
  refine tensor_mod_induction (p := fun y ↦ parD 𝓑 𝓦 y ∈ (𝓦.tensor 𝓑).gr (i + 1))
    (by rw [map_zero]; exact zero_mem _) (fun x y h h' ↦ by rw [map_add]; exact add_mem h h')
    (fun r x h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) (fun s t hst b hb x hx ↦ ?_) hy
  rw [parD_tmk]
  have := tmk_mem (𝓦 := 𝓦) (𝓑.d_mem hb) hx
  rwa [show s + 1 + t = i + 1 by omega] at this

theorem parD_smul {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (y : TMod 𝓑 𝓦) :
    parD 𝓑 𝓦 (tm 𝓑 𝓐 b 1 • y) = i.negOnePow • tm 𝓑 𝓐 b 1 • parD 𝓑 𝓦 y + tm 𝓑 𝓐 (𝓑.d b) 1 • y := by
  refine LinearMap.congr_fun (f := parD 𝓑 𝓦 ∘ₗ Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b 1))
    (g := i.negOnePow • (Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b 1) ∘ₗ parD 𝓑 𝓦) +
      Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 (𝓑.d b) 1)) (tmk_ext fun s t b' _ x _ ↦ ?_) y
  change parD 𝓑 𝓦 (tm 𝓑 𝓐 b 1 • tmk 𝓑 𝓦 b' x) =
    i.negOnePow • tm 𝓑 𝓐 b 1 • parD 𝓑 𝓦 (tmk 𝓑 𝓦 b' x) + tm 𝓑 𝓐 (𝓑.d b) 1 • tmk 𝓑 𝓦 b' x
  rw [tm_one_smul_tmk, parD_tmk, parD_tmk, tm_one_smul_tmk, tm_one_smul_tmk, 𝓑.d_mul hb, map_add,
    map_units_smul, LinearMap.add_apply, LinearMap.smul_apply, add_comm]

/-- The Leibniz rule for the coefficients in `𝓑`, when the anchor of `b ⊗ 1` is `d b ⊗ 1`. -/
def BLeib (q : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦) : Prop :=
  ∀ ⦃i b⦄, b ∈ 𝓑.gr i → ∀ y c, q (ι (𝓦.tensor 𝓑).gr (tm 𝓑 𝓐 b 1 • y) * c) =
    i.negOnePow • tm 𝓑 𝓐 b 1 • q (ι (𝓦.tensor 𝓑).gr y * c) +
      counit (𝓦.tensor 𝓑).gr c • tm 𝓑 𝓐 (𝓑.d b) 1 • y

variable {Q : TAlg 𝓑 𝓐 →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐}
  {q : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦}

/-- The Leibniz rule for the scalar `a` of degree `i`. -/
def LeibAt (q : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦)
    (Q : TAlg 𝓑 𝓐 →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (i : ℤ) (a : TAlg 𝓑 𝓐) : Prop :=
  ∀ j, ∀ y ∈ (𝓦.tensor 𝓑).gr j, ∀ c, q (ι (𝓦.tensor 𝓑).gr (a • y) * c) =
    i.negOnePow • a • q (ι (𝓦.tensor 𝓑).gr y * c) + Q a (sg (GSym.gr (𝓦.tensor 𝓑).gr) j c) • y

theorem bLeib_of_leibAt (h : ∀ i, ∀ b ∈ 𝓑.gr i, LeibAt q Q i (tm 𝓑 𝓐 b 1))
    (hQb : ∀ b z, Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1) :
    BLeib q := by
  intro i b hb y c
  induction y using Decomposition.inductionOn (𝓦.tensor 𝓑).gr with
  | zero => simp
  | homogeneous y => rw [h i b hb _ _ y.2, hQb, counit_sg, smul_assoc]
  | add y y' h h' => simp only [smul_add, map_add, add_mul, h, h']; abel

theorem leibAt_of_bLeib (h : BLeib q)
    (hQb : ∀ b z, Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1) {i : ℤ} {b : B}
    (hb : b ∈ 𝓑.gr i) : LeibAt q Q i (tm 𝓑 𝓐 b 1) := fun j y _ c ↦ by
  rw [h hb, hQb, counit_sg, smul_assoc]

theorem LeibAt.mul (hQ : ∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i,
      IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr (i + 1) (Q a))
    (hQmul : ∀ i j, ∀ a ∈ (𝓑.tensor 𝓐).gr i, ∀ b ∈ (𝓑.tensor 𝓐).gr j, ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    {i i' : ℤ} {a a' : TAlg 𝓑 𝓐} (ha : a ∈ (𝓑.tensor 𝓐).gr i) (ha' : a' ∈ (𝓑.tensor 𝓐).gr i')
    (h : LeibAt q Q i a) (h' : LeibAt q Q i' a') : LeibAt q Q (i + i') (a * a') := by
  intro j y hy c
  rw [mul_smul, h _ _ ((𝓦.tensor 𝓑).smul_mem ha' hy), h' _ _ hy, hQmul _ _ _ ha _ ha',
    smul_add a, smul_add i.negOnePow, act_units_smul a, negOnePow_smul_smul, ← mul_smul a a',
    ← mul_smul _ a' y, anchor_swap (hQ i a ha) ha', add_smul, smul_assoc i.negOnePow,
    mul_smul a (Q a' _), add_assoc]
  congr 1
  rw [add_comm]

variable (𝓑) in
/-- The multilinear extension of the map `ψ` of degree one. -/
noncomputable def psiExt (ψ : GSym 𝓦.gr →ₗ[k] TMod 𝓑 𝓦) :
    GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦 :=
  parExt (𝓑 := 𝓑) (parAct 𝓐 (TMod 𝓑 𝓦) (.id 𝓑)) 1 ψ

theorem parLin_psiExt (ψ : GSym 𝓦.gr →ₗ[k] TMod 𝓑 𝓦) :
    ParLin (parAct 𝓐 (TMod 𝓑 𝓦) (.id 𝓑)) 1 (psiExt 𝓑 ψ) := parLin_parExt (parAct_mul (.id 𝓑)) 1 ψ

theorem psiExt_incS (ψ : GSym 𝓦.gr →ₗ[k] TMod 𝓑 𝓦) (c : GSym 𝓦.gr) :
    psiExt 𝓑 ψ (incS 𝓑 𝓦 c) = ψ c := parExt_incS (parAct_one _) 1 ψ c

variable (𝓑) in
/-- The brackets on the scalar extension which are determined by their values `ψ` on the words of
`𝓦`: the multilinear extension of `ψ`, and the part `d b ⊗ x` of the differential. -/
noncomputable def bracketExt (ψ : GSym 𝓦.gr →ₗ[k] TMod 𝓑 𝓦) :
    GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦 :=
  psiExt 𝓑 ψ + parD 𝓑 𝓦 ∘ₗ letter (𝓦.tensor 𝓑).gr

section

variable (ψ : GSym 𝓦.gr →ₗ[k] TMod 𝓑 𝓦)

theorem bracketExt_apply (c : GSym (𝓦.tensor 𝓑).gr) :
    bracketExt 𝓑 ψ c = psiExt 𝓑 ψ c + parD 𝓑 𝓦 (letter (𝓦.tensor 𝓑).gr c) := rfl

theorem bracketExt_ι_mul (y : TMod 𝓑 𝓦) (c : GSym (𝓦.tensor 𝓑).gr) :
    bracketExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr y * c) = psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr y * c) +
      counit (𝓦.tensor 𝓑).gr c • parD 𝓑 𝓦 y := by
  rw [bracketExt_apply, letter_ι_mul, map_smul]

theorem bracketExt_incS (c : GSym 𝓦.gr) : bracketExt 𝓑 ψ (incS 𝓑 𝓦 c) = ψ c := by
  rw [bracketExt_apply, psiExt_incS, incS_letter, parD_tmk, Cdga.d_one, map_zero,
    LinearMap.zero_apply, add_zero]

theorem psiExt_tmk_mul {r : ℤ} {b : B} (hb : b ∈ 𝓑.gr r) (x : W) (c : GSym (𝓦.tensor 𝓑).gr) :
    psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x) * c) =
      r.negOnePow • tm 𝓑 𝓐 b 1 • psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * c) := by
  rw [parLin_psiExt ψ hb, one_mul, parAct_id_apply]

theorem psiExt_smul_mul {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (y : TMod 𝓑 𝓦)
    (c : GSym (𝓦.tensor 𝓑).gr) : psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tm 𝓑 𝓐 b 1 • y) * c) =
      i.negOnePow • tm 𝓑 𝓐 b 1 • psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr y * c) := by
  refine LinearMap.congr_fun (f := psiExt 𝓑 ψ ∘ₗ (mulι (𝒲 := (𝓦.tensor 𝓑).gr)).flip c ∘ₗ
    Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b 1)) (g := i.negOnePow •
      (Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b 1) ∘ₗ psiExt 𝓑 ψ ∘ₗ
        (mulι (𝒲 := (𝓦.tensor 𝓑).gr)).flip c))
    (tmk_ext fun s t b' hb' x hx ↦ ?_) y
  change psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tm 𝓑 𝓐 b 1 • tmk 𝓑 𝓦 b' x) * c) =
    i.negOnePow • tm 𝓑 𝓐 b 1 • psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b' x) * c)
  rw [tm_one_smul_tmk, psiExt_tmk_mul ψ (mul_mem_gr hb hb'), psiExt_tmk_mul ψ hb', act_units_smul,
    negOnePow_smul_smul, ← mul_smul (tm 𝓑 𝓐 b 1), tm_one_mul_tm]

theorem bLeib_bracketExt : BLeib (bracketExt 𝓑 ψ) := by
  intro i b hb y c
  rw [bracketExt_ι_mul, bracketExt_ι_mul, parD_smul hb, psiExt_smul_mul ψ hb,
    smul_add (tm 𝓑 𝓐 b 1), smul_add, smul_add, smul_comm (tm 𝓑 𝓐 b 1),
    smul_comm i.negOnePow (counit _ c), add_assoc]

variable {ψ}

/-- The Leibniz rule for a letter `1 ⊗ (a x)`. -/
theorem psiExt_one_tmk (hQlin : ∀ j, ∀ b ∈ (𝓑.tensor 𝓐).gr j, IsLin (𝓦.tensor 𝓑) (j + 1) (Q b))
    {i j : ℤ} {a : A} {x : W} (ha : a ∈ 𝓐.gr i) (hx : x ∈ 𝓦.gr j)
    (hψ' : ∀ c, ψ (ι 𝓦.gr (a • x) * c) = i.negOnePow • tm 𝓑 𝓐 1 a • ψ (ι 𝓦.gr x * c) +
        Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 (sg (GSym.gr 𝓦.gr) j c)) • tmk 𝓑 𝓦 1 x)
    (c : GSym (𝓦.tensor 𝓑).gr) :
    psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 (a • x)) * c) =
      i.negOnePow • tm 𝓑 𝓐 1 a • psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * c) +
        Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) j c) • tmk 𝓑 𝓦 1 x := by
  have hg := parLin_psiExt (𝓑 := 𝓑) ψ
  have h₁ := hg.curry (tmk_one_mem (𝓑 := 𝓑) (𝓦.smul_mem ha hx))
  have h₂ := ((hg.curry (tmk_one_mem (𝓑 := 𝓑) hx)).smul_one_tm ha).units_smul i.negOnePow
  have hz : ∀ z : GSym (𝓦.tensor 𝓑).gr, z = 0 →
      Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) j z) • tmk 𝓑 𝓦 1 x = 0 := fun z hz ↦ by
    rw [hz, map_zero, map_zero]
    exact zero_smul (TAlg 𝓑 𝓐) (tmk 𝓑 𝓦 1 x)
  have h₃ : ParLin (parAct 𝓐 (TMod 𝓑 𝓦) (.id 𝓑)) (i + 1 + j)
      ((LinearMap.toSpanSingleton (TAlg 𝓑 𝓐) (TMod 𝓑 𝓦) (tmk 𝓑 𝓦 1 x)).restrictScalars k ∘ₗ
        Q (tm 𝓑 𝓐 1 a) ∘ₗ sg (GSym.gr (𝓦.tensor 𝓑).gr) j) := by
    intro r b hb y c
    change Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) j
        (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b y) * c)) • tmk 𝓑 𝓦 1 x =
      ((i + 1 + j) * r).negOnePow • tm 𝓑 𝓐 b 1 • Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) j
        (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 y) * c)) • tmk 𝓑 𝓦 1 x
    induction y using Decomposition.inductionOn 𝓦.gr with
    | zero =>
      rw [hz _ (by rw [map_zero, map_zero, zero_mul]), hz _ (by rw [map_zero, map_zero, zero_mul]),
        smul_zero, smul_zero]
    | add y y' h h' => simp only [map_add, add_mul, add_smul, h, h', smul_add]
    | @homogeneous t y =>
      rw [sg_ι_mul (tmk_mem hb y.2), sg_ι_mul (tmk_one_mem y.2), map_units_smul, map_units_smul,
        parLin_of_isLin (hQlin _ _ (one_tm_mem ha)) hb, parAct_id_apply, smul_assoc,
        smul_assoc, smul_assoc, smul_assoc, act_units_smul, negOnePow_smul_smul,
        negOnePow_smul_smul]
      refine congrArg (· • _) ?_
      koszul_sign
  have e₁ : Even (1 + (i + j) - (i + 1 + j)) := by
    rw [show 1 + (i + j) - (i + 1 + j) = 0 by ring]; exact Even.zero
  have e₂ : Even (1 + j + i - (i + 1 + j)) := by
    rw [show 1 + j + i - (i + 1 + j) = 0 by ring]; exact Even.zero
  refine LinearMap.congr_fun ((h₁.congr e₁).ext ((h₂.congr e₂).add h₃) fun c ↦ ?_) c
  change psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 (a • x)) * incS 𝓑 𝓦 c) =
    i.negOnePow • tm 𝓑 𝓐 1 a • psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * incS 𝓑 𝓦 c) +
      Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) j (incS 𝓑 𝓦 c)) • tmk 𝓑 𝓦 1 x
  rw [← incS_ι_mul, ← incS_ι_mul, psiExt_incS, psiExt_incS, ← incS_sg]
  exact hψ' c

theorem leibAt_one_tm
    (hQ : ∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i,
      IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr (i + 1) (Q a))
    (hQlin : ∀ j, ∀ b ∈ (𝓑.tensor 𝓐).gr j, IsLin (𝓦.tensor 𝓑) (j + 1) (Q b))
    {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i)
    (hψ' : ∀ j, ∀ x ∈ 𝓦.gr j, ∀ c, ψ (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • tm 𝓑 𝓐 1 a • ψ (ι 𝓦.gr x * c) +
        Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 (sg (GSym.gr 𝓦.gr) j c)) • tmk 𝓑 𝓦 1 x) :
    LeibAt (bracketExt 𝓑 ψ) Q i (tm 𝓑 𝓐 1 a) := by
  intro m y hy c
  refine tensor_mod_induction (p := fun y ↦
    bracketExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tm 𝓑 𝓐 1 a • y) * c) =
      i.negOnePow • tm 𝓑 𝓐 1 a • bracketExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr y * c) +
        Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) m c) • y)
    (by simp only [smul_zero, map_zero, zero_mul, add_zero])
    (fun x y h h' ↦ by simp only [smul_add, map_add, add_mul, h, h']; abel)
    (fun r x h ↦ by
      rw [smul_comm (tm 𝓑 𝓐 1 a) r, map_smul, smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc,
        map_smul, smul_add, smul_comm (tm 𝓑 𝓐 1 a) r, smul_comm r i.negOnePow,
        smul_comm r (Q (tm 𝓑 𝓐 1 a) _)]) ?_ hy
  intro r l hrl b hb x hx
  subst hrl
  have e₄ : Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) (r + l) c) • tmk 𝓑 𝓦 b x =
      (r * (i + 1)).negOnePow • tm 𝓑 𝓐 b 1 •
        Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) l c) • tmk 𝓑 𝓦 1 x := by
    rw [← tm_one_smul_one_tmk b x, ← mul_smul, anchor_swap (hQ i _ (one_tm_mem ha)) (tm_one_mem hb),
      smul_assoc, mul_smul]
  rw [one_tm_smul_tmk ha hb, map_units_smul, smul_mul_assoc, map_units_smul, bracketExt_ι_mul,
    bracketExt_ι_mul, psiExt_tmk_mul ψ hb, psiExt_tmk_mul ψ hb x,
    psiExt_one_tmk hQlin ha hx (hψ' l x hx), e₄, parD_tmk, parD_tmk, smul_add (tm 𝓑 𝓐 1 a),
    smul_comm (tm 𝓑 𝓐 1 a) (counit _ c), one_tm_smul_tmk ha (𝓑.d_mem hb), act_units_smul,
    one_tm_smul_tm_one ha hb, smul_add (tm 𝓑 𝓐 b 1), act_units_smul (tm 𝓑 𝓐 b 1)]
  generalize tm 𝓑 𝓐 b 1 • tm 𝓑 𝓐 1 a • psiExt 𝓑 ψ (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 1 x) * c) = u₁
  generalize tm 𝓑 𝓐 b 1 • Q (tm 𝓑 𝓐 1 a) (sg (GSym.gr (𝓦.tensor 𝓑).gr) l c) • tmk 𝓑 𝓦 1 x = u₂
  generalize tmk 𝓑 𝓦 (𝓑.d b) (a • x) = u₃
  simp only [smul_add, smul_comm _ (counit (𝓦.tensor 𝓑).gr c), negOnePow_smul_smul]
  rw [negOnePow_congr (a := i * r + (r + i)) (b := i + (r + i * r)) (by
      rw [show i * r + (r + i) - (i + (r + i * r)) = 0 by ring]; exact Even.zero),
    show (i + i * (r + 1)).negOnePow = (i * r).negOnePow by koszul_sign,
    show (i * r + r).negOnePow = (r * (i + 1)).negOnePow by koszul_sign]
  abel

end

theorem leibAt_of_mem (hQ : ∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i,
      IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr (i + 1) (Q a))
    (hQmul : ∀ i j, ∀ a ∈ (𝓑.tensor 𝓐).gr i, ∀ b ∈ (𝓑.tensor 𝓐).gr j, ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    (hb : ∀ i, ∀ b ∈ 𝓑.gr i, LeibAt q Q i (tm 𝓑 𝓐 b 1))
    (ha : ∀ i, ∀ a ∈ 𝓐.gr i, LeibAt q Q i (tm 𝓑 𝓐 1 a)) {m : ℤ} {a : TAlg 𝓑 𝓐}
    (ha' : a ∈ (𝓑.tensor 𝓐).gr m) : LeibAt q Q m a := by
  intro j y hy c
  refine tensor_alg_induction (p := fun a ↦ q (ι (𝓦.tensor 𝓑).gr (a • y) * c) =
    m.negOnePow • a • q (ι (𝓦.tensor 𝓑).gr y * c) +
      Q a (sg (GSym.gr (𝓦.tensor 𝓑).gr) j c) • y) (by
      have h0 : ∀ t : TAlg 𝓑 𝓐, t = 0 → ∀ y : TMod 𝓑 𝓦, t • y = 0 := fun t ht y ↦ by
        rw [ht]; exact zero_smul (TAlg 𝓑 𝓐) y
      have e₁ : q (ι (𝓦.tensor 𝓑).gr ((0 : TAlg 𝓑 𝓐) • y) * c) = 0 := by
        rw [h0 0 rfl, map_zero, zero_mul, map_zero]
      have e₂ : Q 0 (sg (GSym.gr (𝓦.tensor 𝓑).gr) j c) • y = 0 :=
        h0 _ (by rw [map_zero, LinearMap.zero_apply]) y
      rw [e₁, e₂, h0 0 rfl, smul_zero, add_zero])
    (fun a a' h h' ↦ by
      simp only [add_smul, map_add, add_mul, LinearMap.add_apply, smul_add, h, h']; abel)
    (fun r a h ↦ by
      rw [smul_assoc, map_smul, smul_mul_assoc, map_smul, h, map_smul, LinearMap.smul_apply,
        smul_assoc, smul_assoc, smul_add, smul_comm r]) ?_ ha'
  intro s t hst b hb' a ha''
  subst hst
  rw [← tm_one_mul_one_tm b a]
  exact (hb s b hb').mul hQ hQmul (tm_one_mem hb') (one_tm_mem ha'') (ha t a ha'') j y hy c

/-- The brackets on the scalar extension which are determined by their values `ψ` on the words of
`𝓦`. -/
theorem exists_bracket
    (hQ : ∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i,
      IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr (i + 1) (Q a))
    (hQmul : ∀ i j, ∀ a ∈ (𝓑.tensor 𝓐).gr i, ∀ b ∈ (𝓑.tensor 𝓐).gr j, ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    (hQlin : ∀ j, ∀ b ∈ (𝓑.tensor 𝓐).gr j, IsLin (𝓦.tensor 𝓑) (j + 1) (Q b))
    (hQb : ∀ b z, Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1)
    {ψ : GSym 𝓦.gr →ₗ[k] TMod 𝓑 𝓦} (hψ : IsHomog (GSym.gr 𝓦.gr) (𝓦.tensor 𝓑).gr 1 ψ)
    (hψ1 : ψ 1 = 0)
    (hψ' : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ j, ∀ x ∈ 𝓦.gr j, ∀ c, ψ (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • tm 𝓑 𝓐 1 a • ψ (ι 𝓦.gr x * c) +
        Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 (sg (GSym.gr 𝓦.gr) j c)) • tmk 𝓑 𝓦 1 x) :
    ∃ q : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦,
      IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓦.tensor 𝓑).gr 1 q ∧ q 1 = 0 ∧
      (∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i, LeibAt q Q i a) ∧ (∀ c, q (incS 𝓑 𝓦 c) = ψ c) ∧
      ∀ i, ∀ b ∈ 𝓑.gr i, ∀ x, q (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x)) =
        tmk 𝓑 𝓦 (𝓑.d b) x + i.negOnePow • tm 𝓑 𝓐 b 1 • ψ (ι 𝓦.gr x) := by
  refine ⟨bracketExt 𝓑 ψ, ?_, ?_, fun m a ha ↦ leibAt_of_mem hQ hQmul
    (fun i b hb ↦ leibAt_of_bLeib (bLeib_bracketExt ψ) hQb hb)
    (fun i a ha ↦ leibAt_one_tm hQ hQlin ha (hψ' i a ha)) ha, bracketExt_incS ψ,
    fun i b hb x ↦ ?_⟩
  · refine (isHomog_parExt_parAct (𝓦.tensor 𝓑).smul_mem hψ).add fun i c hc ↦ ?_
    have := isHomog_letter i c hc
    rw [add_zero] at this
    exact parD_mem this
  · have := bracketExt_incS (𝓑 := 𝓑) ψ 1
    rwa [map_one, hψ1] at this
  · have h := bracketExt_ι_mul ψ (tmk 𝓑 𝓦 b x) 1
    have h' := psiExt_incS (𝓑 := 𝓑) ψ (ι 𝓦.gr x)
    rw [incS_ι] at h'
    rw [psiExt_tmk_mul ψ hb, mul_one, mul_one, h', counit_one, one_smul, parD_tmk] at h
    rw [h, add_comm]

end Bracket

section Square

variable {𝓦 : GrModule 𝓐 W}

omit [IsScalarTower k A W] in
theorem anchorSq_add (q : GSym 𝓦.gr →ₗ[k] W) (Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) (n : ℤ) (e e' : A) :
    anchorSq q Q n (e + e') = anchorSq q Q n e + anchorSq q Q n e' := by
  rw [anchorSq, map_add, ins_add_left, LinearMap.add_comp, smul_add, anchorSq, anchorSq]
  abel

omit [IsScalarTower k A W] in
theorem anchorSq_smul (q : GSym 𝓦.gr →ₗ[k] W) (Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) (n : ℤ) (r : k)
    (e : A) : anchorSq q Q n (r • e) = r • anchorSq q Q n e := by
  rw [anchorSq, map_smul, ins_smul_left, LinearMap.smul_comp, anchorSq, smul_add, smul_comm r]

variable {Q : TAlg 𝓑 𝓐 →ₗ[k] GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐}
  {q : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦}

/-- The anchor of a product `(b ⊗ 1) u`. -/
theorem anchor_tm_mul
    (hQmul : ∀ i j, ∀ a ∈ (𝓑.tensor 𝓐).gr i, ∀ b ∈ (𝓑.tensor 𝓐).gr j, ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    (hQb : ∀ b z, Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1)
    {i : ℤ} {b : B} (hb : b ∈ 𝓑.gr i) (u : TAlg 𝓑 𝓐) (z : GSym (𝓦.tensor 𝓑).gr) :
    Q (tm 𝓑 𝓐 b 1 * u) z = counit (𝓦.tensor 𝓑).gr z • (tm 𝓑 𝓐 (𝓑.d b) 1 * u) +
      i.negOnePow • (tm 𝓑 𝓐 b 1 * Q u z) := by
  induction u using Decomposition.inductionOn (𝓑.tensor 𝓐).gr with
  | zero => simp
  | add u u' h h' => simp only [mul_add, map_add, LinearMap.add_apply, smul_add, h, h']; abel
  | @homogeneous j u =>
    rw [hQmul i j _ (tm_one_mem hb) _ u.2, hQb, mul_smul_comm,
      (𝓑.tensor 𝓐).comm u.2 (tm_one_mem (𝓑.d_mem hb)), smul_comm _ (counit _ z),
      negOnePow_smul_smul, negOnePow_congr (a := j * (i + 1) + j * (i + 1)) (b := 0) (by
        rw [sub_zero]; exact ⟨_, rfl⟩), Int.negOnePow_zero, one_smul]

/-- The square of the anchor vanishes if it vanishes on the words of `𝓦`. -/
theorem anchorSq_eq_zero (hq : IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓦.tensor 𝓑).gr 1 q)
    (hleib : ∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i, LeibAt q Q i a)
    (hQ : ∀ i, ∀ a ∈ (𝓑.tensor 𝓐).gr i,
      IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) (𝓑.tensor 𝓐).gr (i + 1) (Q a))
    (hQmul : ∀ i j, ∀ a ∈ (𝓑.tensor 𝓐).gr i, ∀ b ∈ (𝓑.tensor 𝓐).gr j, ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    (hQlin : ∀ j, ∀ b ∈ (𝓑.tensor 𝓐).gr j, IsLin (𝓦.tensor 𝓑) (j + 1) (Q b))
    (hQb : ∀ b z, Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1)
    (h : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ c, anchorSq q Q i (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 c) = 0) {m : ℤ}
    {a : TAlg 𝓑 𝓐} (ha : a ∈ (𝓑.tensor 𝓐).gr m) : anchorSq q Q m a = 0 := by
  have h₁ : ∀ i, ∀ a ∈ 𝓐.gr i, anchorSq q Q i (tm 𝓑 𝓐 1 a) = 0 := fun i a ha ↦
    (parLin_of_isLin (isLin_anchorSq hq (fun h ↦ hQ _ _ h) (fun h h' ↦ hQmul _ _ _ h _ h')
      (fun h ↦ hQlin _ _ h) (fun h h' ↦ hleib _ _ h _ _ h') (one_tm_mem ha))).eq_zero (h i a ha)
  refine tensor_alg_induction (p := fun a ↦ anchorSq q Q m a = 0) ?_
    (fun x y h h' ↦ by rw [anchorSq_add, h, h', add_zero])
    (fun r x h ↦ by rw [anchorSq_smul, h, smul_zero]) (fun i j hij b hb a ha ↦ ?_) ha
  · have := anchorSq_smul q Q m (0 : k) 0
    rwa [zero_smul, zero_smul] at this
  · refine LinearMap.ext fun z ↦ ?_
    have h₂ : TensorProduct.lift (Q ∘ₗ Q (tm 𝓑 𝓐 b 1 * tm 𝓑 𝓐 1 a)) =
        Q (tm 𝓑 𝓐 (𝓑.d b) 1 * tm 𝓑 𝓐 1 a) ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ
          LinearMap.rTensor (GSym (𝓦.tensor 𝓑).gr) (counit (𝓦.tensor 𝓑).gr) +
        i.negOnePow • (LinearMap.mul k (TAlg 𝓑 𝓐) (tm 𝓑 𝓐 (𝓑.d b) 1) ∘ₗ Q (tm 𝓑 𝓐 1 a) ∘ₗ
          (TensorProduct.rid k _).toLinearMap ∘ₗ
            LinearMap.lTensor (GSym (𝓦.tensor 𝓑).gr) (counit (𝓦.tensor 𝓑).gr)) +
        LinearMap.mul k (TAlg 𝓑 𝓐) (tm 𝓑 𝓐 b 1) ∘ₗ TensorProduct.lift (Q ∘ₗ Q (tm 𝓑 𝓐 1 a)) :=
      TensorProduct.ext' fun u v ↦ by
        have e₁ : (TensorProduct.lid k (GSym (𝓦.tensor 𝓑).gr)).toLinearMap (LinearMap.rTensor
          (GSym (𝓦.tensor 𝓑).gr) (counit (𝓦.tensor 𝓑).gr) (u ⊗ₜ v)) =
            counit (𝓦.tensor 𝓑).gr u • v := by simp
        have e₂ : (TensorProduct.rid k (GSym (𝓦.tensor 𝓑).gr)).toLinearMap (LinearMap.lTensor
          (GSym (𝓦.tensor 𝓑).gr) (counit (𝓦.tensor 𝓑).gr) (u ⊗ₜ v)) =
            counit (𝓦.tensor 𝓑).gr v • u := by simp
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, e₁, e₂,
          TensorProduct.lift.tmul, LinearMap.mul_apply']
        rw [anchor_tm_mul hQmul hQb hb, map_add, map_units_smul, LinearMap.add_apply,
          LinearMap.smul_apply, anchor_tm_mul hQmul hQb hb, map_smul, map_smul, map_smul,
          LinearMap.smul_apply, smul_add, negOnePow_smul_smul, mul_smul_comm,
          negOnePow_congr (a := i + i) (b := 0) (by rw [sub_zero]; exact ⟨_, rfl⟩),
          Int.negOnePow_zero, one_smul, add_assoc]
    have h₃ : ins (Q (tm 𝓑 𝓐 b 1 * tm 𝓑 𝓐 1 a)) Q z = tm 𝓑 𝓐 b 1 * ins (Q (tm 𝓑 𝓐 1 a)) Q z := by
      rw [ins, LinearMap.comp_apply, h₂]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.mul_apply', LinearEquiv.coe_toLinearMap, lid_comul, rid_comul]
      rw [anchor_tm_mul hQmul hQb (𝓑.d_mem hb), 𝓑.d_d, map_zero, LinearMap.zero_apply, zero_mul,
        smul_zero, zero_add, Int.negOnePow_succ, Units.neg_smul, neg_add_cancel, zero_add, ins,
        LinearMap.comp_apply]
    have h₄ := LinearMap.congr_fun (h₁ j a ha) z
    rw [anchorSq_apply, LinearMap.zero_apply] at h₄
    rw [anchorSq_apply, ← tm_one_mul_one_tm b a, h₃, anchor_tm_mul hQmul hQb hb, counit_coder,
      zero_smul, zero_add, negOnePow_smul_smul, LinearMap.zero_apply,
      show (m + i).negOnePow = j.negOnePow by subst hij; koszul_sign, ← mul_smul_comm, ← mul_add,
      h₄, mul_zero]

theorem coder_incS {q₀ : GSym 𝓦.gr →ₗ[k] W} (h : ∀ c, q (incS 𝓑 𝓦 c) = tmk 𝓑 𝓦 1 (q₀ c))
    (c : GSym 𝓦.gr) : coder q (incS 𝓑 𝓦 c) = incS 𝓑 𝓦 (coder q₀ c) :=
  (map_coder (tmk 𝓑 𝓦 1) (fun _ _ hx ↦ tmk_one_mem hx) (fun c ↦ (h c).symm) c).symm

theorem ins_incS {Q₀ : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (h : ∀ a c, Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 c) = tm 𝓑 𝓐 1 (Q₀ a c)) (a : A) (c : GSym 𝓦.gr) :
    ins (Q (tm 𝓑 𝓐 1 a)) Q (incS 𝓑 𝓦 c) = tm 𝓑 𝓐 1 (ins (Q₀ a) Q₀ c) := by
  have e : TensorProduct.lift (Q ∘ₗ Q (tm 𝓑 𝓐 1 a)) ∘ₗ
      TensorProduct.map (incS 𝓑 𝓦).toLinearMap (incS 𝓑 𝓦).toLinearMap =
        tm 𝓑 𝓐 1 ∘ₗ TensorProduct.lift (Q₀ ∘ₗ Q₀ a) := TensorProduct.ext' fun u v ↦ by
    change Q (Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 u)) (incS 𝓑 𝓦 v) = tm 𝓑 𝓐 1 (Q₀ (Q₀ a u) v)
    rw [h, h]
  rw [ins, LinearMap.comp_apply, ins, LinearMap.comp_apply]
  exact (congrArg _ (comul_map (tmk 𝓑 𝓦 1) (fun _ _ hx ↦ tmk_one_mem hx) c)).trans
    (LinearMap.congr_fun e (comul c))

/-- The scalar extension of an `L∞`-algebroid on a graded module. -/
theorem exists_tensor_gr (𝓑 : Cdga k B) (ℓ : LInfAlgebroid 𝓦) :
    ∃ ℓ' : LInfAlgebroid (𝓦.tensor 𝓑),
      (∀ i, ∀ b ∈ 𝓑.gr i, ∀ x, ℓ'.q (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x)) =
        tmk 𝓑 𝓦 (𝓑.d b) x + i.negOnePow • tmk 𝓑 𝓦 b (ℓ.q (ι 𝓦.gr x))) ∧
      (∀ c, ℓ'.q (incS 𝓑 𝓦 c) = tmk 𝓑 𝓦 1 (ℓ.q c)) ∧
      (∀ a c, ℓ'.Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 c) = tm 𝓑 𝓐 1 (ℓ.Q a c)) ∧
      ∀ b x c, ℓ'.Q (tm 𝓑 𝓐 b 1) (ι (𝓦.tensor 𝓑).gr x * c) = 0 := by
  obtain ⟨Q, hQ, hQ1, hQmul, hQlin, hQi, hQb⟩ := exists_anchor 𝓑 ℓ.toPreLInfAlgebroid
  obtain ⟨q, hq, hq1, hleib, hqi, hqι⟩ := exists_bracket hQ hQmul hQlin hQb
    (ψ := tmk 𝓑 𝓦 1 ∘ₗ ℓ.q) (fun i c hc ↦ tmk_one_mem (ℓ.isHomog_q i c hc))
    (by rw [LinearMap.comp_apply, ℓ.q_one, map_zero]) (fun i a ha j x hx c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ℓ.leibniz ha hx, map_add, map_units_smul,
        hQi, one_tm_smul_one_tmk, one_tm_smul_one_tmk])
  have hsq : ∀ {m : ℤ} {a : TAlg 𝓑 𝓐}, a ∈ (𝓑.tensor 𝓐).gr m → anchorSq q Q m a = 0 := by
    refine fun ha ↦ anchorSq_eq_zero hq hleib hQ hQmul hQlin hQb (fun i a ha c ↦ ?_) ha
    rw [anchorSq_apply, ins_incS hQi, coder_incS hqi, hQi, ← map_units_smul, ← map_add,
      ℓ.Q_Q ha, map_zero]
  let s : PreLInfAlgebroid (𝓦.tensor 𝓑) :=
    { q := q
      Q := Q
      isHomog_q := hq
      q_one := hq1
      isHomog_Q := fun ha ↦ hQ _ _ ha
      Q_one := hQ1
      Q_mul := fun ha hb ↦ hQmul _ _ _ ha _ hb
      isLin_Q := fun hb ↦ hQlin _ _ hb
      leibniz := fun ha hx ↦ hleib _ _ ha _ _ hx
      Q_Q := fun ha c ↦ LinearMap.congr_fun (hsq ha) c }
  refine ⟨{ s with jacobi := fun c ↦ ?_ }, fun i b hb x ↦ ?_, hqi, hQi, fun b x c ↦ ?_⟩
  · refine LinearMap.congr_fun ((parLin_of_isLin s.isLin_jacobiator).eq_zero fun c ↦ ?_) c
    change q (coder q (incS 𝓑 𝓦 c)) = 0
    rw [coder_incS hqi, hqi, LinearMap.comp_apply, ℓ.jacobi, map_zero]
  · change q (ι (𝓦.tensor 𝓑).gr (tmk 𝓑 𝓦 b x)) = _
    rw [hqι i b hb, LinearMap.comp_apply, tm_one_smul_one_tmk]
  · change Q (tm 𝓑 𝓐 b 1) (ι (𝓦.tensor 𝓑).gr x * c) = 0
    rw [hQb, counit_ι_mul, zero_smul]

end Square

/-! ### Comparison of structures along semilinear maps -/

section Compare

variable {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'}

/-- A homomorphism of algebras is compatible with the action of the signs. -/
theorem algHom_units_smul {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y]
    (f : X →ₐ[k] Y) (u : ℤˣ) (x : X) : f (u • x) = u • f x := map_units_smul f.toLinearMap u x

theorem anchor_tm_one (t : PreLInfAlgebroid (𝓦.tensor 𝓑))
    (h : ∀ b x c, t.Q (tm 𝓑 𝓐 b 1) (ι (𝓦.tensor 𝓑).gr x * c) = 0) (b : B)
    (z : GSym (𝓦.tensor 𝓑).gr) :
    t.Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1 := by
  refine LinearMap.congr_fun (f := t.Q (tm 𝓑 𝓐 b 1))
    (g := (counit (𝓦.tensor 𝓑).gr).smulRight (tm 𝓑 𝓐 (𝓑.d b) 1))
    (GSym.hom_ext ?_ fun i x _ c _ ↦ ?_) z
  · rw [t.Q_one, LinearMap.smulRight_apply, counit_one, one_smul, tensor_d_tm_one]
  · rw [h, LinearMap.smulRight_apply, counit_ι_mul, zero_smul]

theorem bLeib_of_pre {t : PreLInfAlgebroid (𝓦.tensor 𝓑)}
    (h : ∀ b z, t.Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1) :
    BLeib t.q :=
  bLeib_of_leibAt (fun _ _ hb _ _ hy c ↦ t.leibniz (tm_one_mem hb) hy c) h

variable {φ : CdgaHom 𝓑 𝓑'} {π : TMod 𝓑 𝓦 →ₗ[k] TMod 𝓑' 𝓦'}
  (hπ : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i, π x ∈ (𝓦'.tensor 𝓑').gr i)
  (hπ' : ∀ b x, π (tmk 𝓑 𝓦 b x) = tm 𝓑' 𝓐 (φ.toAlgHom b) 1 • π (tmk 𝓑 𝓦 1 x))

include hπ' in
theorem map_tm_smul (b : B) (y : TMod 𝓑 𝓦) :
    π (tm 𝓑 𝓐 b 1 • y) = tm 𝓑' 𝓐 (φ.toAlgHom b) 1 • π y := by
  refine LinearMap.congr_fun (f := π ∘ₗ Algebra.lsmul k k (TMod 𝓑 𝓦) (tm 𝓑 𝓐 b 1))
    (g := Algebra.lsmul k k (TMod 𝓑' 𝓦') (tm 𝓑' 𝓐 (φ.toAlgHom b) 1) ∘ₗ π)
    (tmk_ext fun i j b' _ x _ ↦ ?_) y
  change π (tm 𝓑 𝓐 b 1 • tmk 𝓑 𝓦 b' x) = tm 𝓑' 𝓐 (φ.toAlgHom b) 1 • π (tmk 𝓑 𝓦 b' x)
  rw [tm_one_smul_tmk, hπ', hπ' b', ← mul_smul, tm_one_mul_tm, map_mul]

include hπ' in
/-- Two structures on scalar extensions, compared along a semilinear map `π` of the modules. The
brackets correspond to each other if this is true for the words of `𝓦`. -/
theorem bracket_ext {q : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦}
    {q' : GSym (𝓦'.tensor 𝓑').gr →ₗ[k] TMod 𝓑' 𝓦'} (hq : BLeib q) (hq' : BLeib q')
    (h : ∀ c, π (q (incS 𝓑 𝓦 c)) = q' (GSym.map π hπ (incS 𝓑 𝓦 c))) (z : GSym (𝓦.tensor 𝓑).gr) :
    π (q z) = q' (GSym.map π hπ z) := by
  refine LinearMap.congr_fun (f := π ∘ₗ q) (g := q' ∘ₗ (GSym.map π hπ).toLinearMap)
    (eq_of_parLin (ρ := parAct 𝓐 (TMod 𝓑' 𝓦') φ) (m := 1)
      (E := fun b x c ↦ counit (𝓦.tensor 𝓑).gr c •
        tm 𝓑' 𝓐 (φ.toAlgHom (𝓑.d b)) 1 • π (tmk 𝓑 𝓦 1 x))
      (fun i b hb x c ↦ ?_) (fun i b hb x c ↦ ?_) h) z
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← tm_one_smul_one_tmk b x, hq hb, map_add,
      map_units_smul, map_tm_smul hπ' b, map_smul π (counit _ c), map_tm_smul hπ' (𝓑.d b), one_mul,
      parAct_apply]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul (GSym.map π hπ), map_mul (GSym.map π hπ), map_ι, map_ι,
      hπ' b x, hq' (φ.map_mem hb), counit_map, one_mul, parAct_apply, φ.map_d]

include hπ' in
/-- The anchors correspond to each other along `φ ⊗ 1` and `π` if this is true for the words of `𝓦`.
-/
theorem anchor_ext {s : PreLInfAlgebroid (𝓦.tensor 𝓑)} {t : PreLInfAlgebroid (𝓦'.tensor 𝓑')}
    (hs : ∀ b z, s.Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1)
    (ht : ∀ b z, t.Q (tm 𝓑' 𝓐 b 1) z = counit (𝓦'.tensor 𝓑').gr z • tm 𝓑' 𝓐 (𝓑'.d b) 1)
    (h : ∀ a c, (φ.tensor 𝓐).toAlgHom (s.Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓦 c)) =
      t.Q (tm 𝓑' 𝓐 1 a) (GSym.map π hπ (incS 𝓑 𝓦 c))) (a : TAlg 𝓑 𝓐) (z : GSym (𝓦.tensor 𝓑).gr) :
    (φ.tensor 𝓐).toAlgHom (s.Q a z) = t.Q ((φ.tensor 𝓐).toAlgHom a) (GSym.map π hπ z) := by
  have h₁ : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ z, (φ.tensor 𝓐).toAlgHom (s.Q (tm 𝓑 𝓐 1 a) z) =
      t.Q (tm 𝓑' 𝓐 1 a) (GSym.map π hπ z) := by
    intro i a ha
    refine LinearMap.congr_fun (f := (φ.tensor 𝓐).toAlgHom.toLinearMap ∘ₗ s.Q (tm 𝓑 𝓐 1 a))
      (g := t.Q (tm 𝓑' 𝓐 1 a) ∘ₗ (GSym.map π hπ).toLinearMap)
      (ParLin.ext (ρ := parAct 𝓐 (TAlg 𝓑' 𝓐) φ) (m := i + 1) (fun j b hb x c ↦ ?_)
        (fun j b hb x c ↦ ?_) (h a))
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← tm_one_smul_one_tmk b x,
        s.isLin_Q (one_tm_mem ha) (tm_one_mem hb), map_units_smul, smul_eq_mul, parAct_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, CdgaHom.tensor_tm, smul_eq_mul]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, map_mul (GSym.map π hπ), map_mul (GSym.map π hπ), map_ι, map_ι,
        hπ' b x, t.isLin_Q (one_tm_mem ha) (tm_one_mem (φ.map_mem hb)), parAct_apply]
  have hsm : ∀ {i b}, b ∈ 𝓑.gr i → ∀ u z, _ := fun {i b} hb u z ↦
    anchor_tm_mul (fun _ _ _ h _ h' ↦ s.Q_mul h h') hs (i := i) (b := b) hb u z
  have htm : ∀ {i b}, b ∈ 𝓑'.gr i → ∀ u z, _ := fun {i b} hb u z ↦
    anchor_tm_mul (fun _ _ _ h _ h' ↦ t.Q_mul h h') ht (i := i) (b := b) hb u z
  refine LinearMap.congr_fun (f := (φ.tensor 𝓐).toAlgHom.toLinearMap ∘ₗ s.Q.flip z)
    (g := t.Q.flip (GSym.map π hπ z) ∘ₗ (φ.tensor 𝓐).toAlgHom.toLinearMap)
    (tm_ext fun i j b hb a ha ↦ ?_) a
  change (φ.tensor 𝓐).toAlgHom (s.Q (tm 𝓑 𝓐 b a) z) =
    t.Q ((φ.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 b a)) (GSym.map π hπ z)
  rw [CdgaHom.tensor_tm, ← tm_one_mul_one_tm b a, ← tm_one_mul_one_tm (φ.toAlgHom b) a, hsm hb,
    htm (φ.map_mem hb), ← h₁ j a ha, counit_map, ← φ.map_d, map_add, map_smul, map_mul,
    CdgaHom.tensor_tm, CdgaHom.tensor_tm, map_one φ.toAlgHom, algHom_units_smul, map_mul,
    CdgaHom.tensor_tm]

theorem tensor_id_apply (a : TAlg 𝓑 𝓐) : ((CdgaHom.id 𝓑).tensor 𝓐).toAlgHom a = a :=
  LinearMap.congr_fun (f := ((CdgaHom.id 𝓑).tensor 𝓐).toAlgHom.toLinearMap) (g := .id)
    (tm_ext fun i j b _ a _ ↦ by
      rw [AlgHom.toLinearMap_apply, CdgaHom.tensor_tm]
      rfl) a

theorem map_incS {p : W →ₗ[k] W'} (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓦'.gr i)
    (h : ∀ x, π (tmk 𝓑 𝓦 1 x) = tmk 𝓑' 𝓦' 1 (p x)) (c : GSym 𝓦.gr) :
    GSym.map π hπ (incS 𝓑 𝓦 c) = incS 𝓑' 𝓦' (GSym.map p hp c) := by
  refine LinearMap.congr_fun (f := (GSym.map π hπ).toLinearMap ∘ₗ (incS 𝓑 𝓦).toLinearMap)
    (g := (incS 𝓑' 𝓦').toLinearMap ∘ₗ (GSym.map p hp).toLinearMap)
    (GSym.hom_ext (by simp) fun i x _ c hc ↦ ?_) c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc ⊢
  rw [incS_ι_mul, map_mul, map_ι, hc, h, map_mul, map_ι, incS_ι_mul]

end Compare

end ParamExt

section Tensor

variable {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M}

/-- The scalar extension of an `L∞`-algebroid. Its brackets extend those of `ℓ`, its unary bracket
is the differential of `𝓑 ⊗ 𝓜`, its anchor extends the anchor of `ℓ`, and the anchor is trivial on
`𝓑`. -/
theorem LInfAlgebroid.exists_tensor (𝓑 : Cdga k B) (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) :
    ∃ ℓ' : LInfAlgebroid (𝓜.tensor 𝓑).toGrModule,
      (∀ x, ℓ'.q (ι _ x) = (𝓜.tensor 𝓑).d x) ∧
      (∀ c, ℓ'.q (incS 𝓑 𝓜.toGrModule c) = tmk 𝓑 𝓜.toGrModule 1 (ℓ.q c)) ∧
      (∀ a c, ℓ'.Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓜.toGrModule c) = tm 𝓑 𝓐 1 (ℓ.Q a c)) ∧
      ∀ b x c, ℓ'.Q (tm 𝓑 𝓐 b 1) (ι _ x * c) = 0 := by
  obtain ⟨ℓ', h₁, h₂, h₃, h₄⟩ := ParamExt.exists_tensor_gr 𝓑 ℓ
  refine ⟨ℓ', fun x ↦ ?_, h₂, h₃, h₄⟩
  refine LinearMap.congr_fun (f := ℓ'.q ∘ₗ ι (𝓜.toGrModule.tensor 𝓑).gr) (g := (𝓜.tensor 𝓑).d)
    (tmk_ext fun i j b hb x _ ↦ ?_) x
  rw [LinearMap.comp_apply, h₁ i b hb, hℓ, tensor_d_tmk 𝓜 hb]

/-- The scalar extension `𝓑 ⊗ ℓ` of an `L∞`-algebroid with differential `𝓜.d`; see
`LInfAlgebroid.tensor_spec` for its characterization. -/
noncomputable def LInfAlgebroid.tensor (𝓑 : Cdga k B) (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) : LInfAlgebroid (𝓜.tensor 𝓑).toGrModule :=
  (ℓ.exists_tensor 𝓑 hℓ).choose

theorem LInfAlgebroid.tensor_spec (𝓑 : Cdga k B) (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) :
    (∀ x, (ℓ.tensor 𝓑 hℓ).q (ι _ x) = (𝓜.tensor 𝓑).d x) ∧
      (∀ c, (ℓ.tensor 𝓑 hℓ).q (incS 𝓑 𝓜.toGrModule c) = tmk 𝓑 𝓜.toGrModule 1 (ℓ.q c)) ∧
      (∀ a c, (ℓ.tensor 𝓑 hℓ).Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓜.toGrModule c) = tm 𝓑 𝓐 1 (ℓ.Q a c)) ∧
      ∀ b x c, (ℓ.tensor 𝓑 hℓ).Q (tm 𝓑 𝓐 b 1) (ι _ x * c) = 0 :=
  (ℓ.exists_tensor 𝓑 hℓ).choose_spec

theorem ParamExt.tensor_Q_tm_one (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) (b : B) (z : GSym (𝓜.toGrModule.tensor 𝓑).gr) :
    (ℓ.tensor 𝓑 hℓ).Q (tm 𝓑 𝓐 b 1) z =
      counit (𝓜.toGrModule.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1 :=
  ParamExt.anchor_tm_one (𝓦 := 𝓜.toGrModule) (ℓ.tensor 𝓑 hℓ).toPreLInfAlgebroid
    (ℓ.tensor_spec 𝓑 hℓ).2.2.2 b z

/-- The scalar extension is determined by the last three properties in
`LInfAlgebroid.tensor_spec`. -/
theorem LInfAlgebroid.eq_tensor {ℓ : LInfAlgebroid 𝓜.toGrModule}
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) {t : LInfAlgebroid (𝓜.tensor 𝓑).toGrModule}
    (h₁ : ∀ c, t.q (incS 𝓑 𝓜.toGrModule c) = tmk 𝓑 𝓜.toGrModule 1 (ℓ.q c))
    (h₂ : ∀ a c, t.Q (tm 𝓑 𝓐 1 a) (incS 𝓑 𝓜.toGrModule c) = tm 𝓑 𝓐 1 (ℓ.Q a c))
    (h₃ : ∀ b x c, t.Q (tm 𝓑 𝓐 b 1) (ι _ x * c) = 0) :
    t.q = (ℓ.tensor 𝓑 hℓ).q ∧ t.Q = (ℓ.tensor 𝓑 hℓ).Q := by
  obtain ⟨-, e₂, e₃, e₄⟩ := ℓ.tensor_spec 𝓑 hℓ
  have htb := ParamExt.anchor_tm_one (𝓦 := 𝓜.toGrModule) t.toPreLInfAlgebroid h₃
  have hsb := ParamExt.tensor_Q_tm_one (𝓑 := 𝓑) ℓ hℓ
  have hid : ∀ i, ∀ x ∈ (𝓜.toGrModule.tensor 𝓑).gr i, (LinearMap.id : _ →ₗ[k] _) x ∈
    (𝓜.toGrModule.tensor 𝓑).gr i := fun _ _ hx ↦ hx
  have hid' : ∀ b x, (LinearMap.id : _ →ₗ[k] _) (tmk 𝓑 𝓜.toGrModule b x) =
      tm 𝓑 𝓐 ((CdgaHom.id 𝓑).toAlgHom b) 1 • (LinearMap.id : _ →ₗ[k] _) (tmk 𝓑 𝓜.toGrModule 1 x) :=
    fun b x ↦ (ParamExt.tm_one_smul_one_tmk b x).symm
  have hm := GSym.map_id_apply hid fun _ ↦ rfl
  constructor
  · refine LinearMap.ext fun z ↦ ?_
    have h := ParamExt.bracket_ext (𝓦 := 𝓜.toGrModule) (φ := .id 𝓑) hid hid'
      (ParamExt.bLeib_of_pre (𝓦 := 𝓜.toGrModule) htb)
      (ParamExt.bLeib_of_pre (𝓦 := 𝓜.toGrModule) hsb) (fun c ↦ by
        rw [hm, LinearMap.id_apply, h₁, e₂]) z
    rwa [hm] at h
  · refine LinearMap.ext fun a ↦ LinearMap.ext fun z ↦ ?_
    have h := ParamExt.anchor_ext (𝓦 := 𝓜.toGrModule) (φ := .id 𝓑) hid hid' htb hsb (fun a c ↦ by
        rw [hm, ParamExt.tensor_id_apply, h₂, e₃]) a z
    rwa [hm, ParamExt.tensor_id_apply, ParamExt.tensor_id_apply] at h

theorem ParamExt.bmap_tmk_eq {𝓦 : GrModule 𝓐 W} (φ : CdgaHom 𝓑 𝓑') (b : B) (x : W) :
    bmap 𝓦 φ (tmk 𝓑 𝓦 b x) = tm 𝓑' 𝓐 (φ.toAlgHom b) 1 • bmap 𝓦 φ (tmk 𝓑 𝓦 1 x) := by
  rw [bmap_tmk, bmap_tmk, map_one φ.toAlgHom, ParamExt.tm_one_smul_one_tmk]

/-- The scalar extensions of `ℓ` are compatible with homomorphisms of the algebra of parameters. -/
theorem LInfAlgebroid.tensor_bmap (φ : CdgaHom 𝓑 𝓑') (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) :
    (∀ z, (ℓ.tensor 𝓑' hℓ).q (bmapS 𝓜.toGrModule φ z) =
      bmap 𝓜.toGrModule φ ((ℓ.tensor 𝓑 hℓ).q z)) ∧
    ∀ a z, (ℓ.tensor 𝓑' hℓ).Q ((φ.tensor 𝓐).toAlgHom a) (bmapS 𝓜.toGrModule φ z) =
      (φ.tensor 𝓐).toAlgHom ((ℓ.tensor 𝓑 hℓ).Q a z) := by
  obtain ⟨-, e₂, e₃, e₄⟩ := ℓ.tensor_spec 𝓑 hℓ
  obtain ⟨-, e₂', e₃', e₄'⟩ := ℓ.tensor_spec 𝓑' hℓ
  have hs := ParamExt.tensor_Q_tm_one (𝓑 := 𝓑) ℓ hℓ
  have ht := ParamExt.tensor_Q_tm_one (𝓑 := 𝓑') ℓ hℓ
  constructor
  · intro z
    refine (ParamExt.bracket_ext (𝓦 := 𝓜.toGrModule) (φ := φ) (bmap_mem φ)
      (ParamExt.bmap_tmk_eq φ) (ParamExt.bLeib_of_pre (𝓦 := 𝓜.toGrModule) hs)
      (ParamExt.bLeib_of_pre (𝓦 := 𝓜.toGrModule) ht) (fun c ↦ ?_) z).symm
    exact ((congrArg _ (e₂ c)).trans (by rw [bmap_tmk, map_one φ.toAlgHom])).trans
      ((congrArg _ (bmapS_incS φ c)).trans (e₂' c)).symm
  · intro a z
    refine (ParamExt.anchor_ext (𝓦 := 𝓜.toGrModule) (φ := φ) (bmap_mem φ)
      (ParamExt.bmap_tmk_eq φ) hs ht (fun a c ↦ ?_) a z).symm
    exact ((congrArg _ (e₃ a c)).trans (by rw [CdgaHom.tensor_tm, map_one φ.toAlgHom])).trans
      ((congrArg _ (bmapS_incS φ c)).trans (e₃' a c)).symm

/-- The scalar extension of a strict morphism is a strict morphism. -/
theorem IsStrictHom.tensor (𝓑 : Cdga k B) {s : LInfAlgebroid 𝓦.toGrModule}
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) {ℓ : LInfAlgebroid 𝓜.toGrModule}
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) {p : W →ₗ[A] M}
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p) :
    IsStrictHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (ℓ.tensor 𝓑 hℓ).toPreLInfAlgebroid
      (lmap 𝓑 p) := by
  obtain ⟨-, e₂, e₃, e₄⟩ := s.tensor_spec 𝓑 hs
  obtain ⟨-, e₂', e₃', e₄'⟩ := ℓ.tensor_spec 𝓑 hℓ
  have hs' := ParamExt.tensor_Q_tm_one (𝓑 := 𝓑) s hs
  have ht := ParamExt.tensor_Q_tm_one (𝓑 := 𝓑) ℓ hℓ
  have hm : ∀ i, ∀ x ∈ (𝓦.toGrModule.tensor 𝓑).gr i,
      ((lmap 𝓑 (𝓦 := 𝓦.toGrModule) (𝓜 := 𝓜.toGrModule) p).restrictScalars k) x ∈
        (𝓜.toGrModule.tensor 𝓑).gr i := lmap_mem p hp.map_mem
  have hm' : ∀ b x, ((lmap 𝓑 (𝓦 := 𝓦.toGrModule) (𝓜 := 𝓜.toGrModule) p).restrictScalars k)
      (tmk 𝓑 𝓦.toGrModule b x) = tm 𝓑 𝓐 ((CdgaHom.id 𝓑).toAlgHom b) 1 •
        ((lmap 𝓑 (𝓦 := 𝓦.toGrModule) (𝓜 := 𝓜.toGrModule) p).restrictScalars k)
          (tmk 𝓑 𝓦.toGrModule 1 x) := fun b x ↦ (ParamExt.tm_one_smul_one_tmk b (p x)).symm
  have hi := ParamExt.map_incS hm (p := p.restrictScalars k) hp.map_mem fun _ ↦ rfl
  refine ⟨hm, fun c ↦ ?_, fun a c ↦ ?_⟩
  · refine ParamExt.bracket_ext (𝓦 := 𝓦.toGrModule) (𝓦' := 𝓜.toGrModule) (φ := .id 𝓑) hm hm'
      (ParamExt.bLeib_of_pre (𝓦 := 𝓦.toGrModule) hs')
      (ParamExt.bLeib_of_pre (𝓦 := 𝓜.toGrModule) ht) (fun c ↦ ?_) c
    exact ((congrArg _ (e₂ c)).trans (congrArg (tmk 𝓑 𝓜.toGrModule 1) (hp.map_q c))).trans
      ((congrArg _ (hi c)).trans (e₂' _)).symm
  · have h := ParamExt.anchor_ext (𝓦 := 𝓦.toGrModule) (𝓦' := 𝓜.toGrModule) (φ := .id 𝓑) hm hm'
      hs' ht (fun a c ↦ (ParamExt.tensor_id_apply _).trans <|
        ((e₃ a c).trans (congrArg (tm 𝓑 𝓐 1) (hp.map_Q a c))).trans
          ((congrArg _ (hi c)).trans (e₃' a _)).symm) a c
    rwa [ParamExt.tensor_id_apply, ParamExt.tensor_id_apply] at h

end Tensor

namespace ParamExt

attribute [local instance] smulCommClass_tAlg smulCommClass_units_tAlg isScalarTower_tAlg

theorem bracket_ext_id {𝓦 : GrModule 𝓐 W} {q q' : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦}
    (hq : BLeib q) (hq' : BLeib q') (h : ∀ c, q (incS 𝓑 𝓦 c) = q' (incS 𝓑 𝓦 c)) : q = q' :=
  eq_of_parLin (ρ := parAct 𝓐 (TMod 𝓑 𝓦) (.id 𝓑)) (m := 1)
    (E := fun b x c ↦ counit (𝓦.tensor 𝓑).gr c • tm 𝓑 𝓐 (𝓑.d b) 1 • tmk 𝓑 𝓦 1 x)
    (fun i b hb x c ↦ by rw [← tm_one_smul_one_tmk b x, hq hb, one_mul, parAct_id_apply])
    (fun i b hb x c ↦ by rw [← tm_one_smul_one_tmk b x, hq' hb, one_mul, parAct_id_apply]) h

theorem bmapS_id (𝓦 : GrModule 𝓐 W) (z : GSym (𝓦.tensor 𝓑).gr) : bmapS 𝓦 (.id 𝓑) z = z :=
  GSym.map_id_apply (bmap_mem _) bmap_id z

theorem bmapS_comp (𝓦 : GrModule 𝓐 W) (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑')
    (z : GSym (𝓦.tensor 𝓑).gr) : bmapS 𝓦 (ψ.comp φ) z = bmapS 𝓦 ψ (bmapS 𝓦 φ z) := by
  refine LinearMap.congr_fun (f := (bmapS 𝓦 (ψ.comp φ)).toLinearMap)
    (g := (bmapS 𝓦 ψ).toLinearMap ∘ₗ (bmapS 𝓦 φ).toLinearMap)
    (GSym.hom_ext (by simp) fun i x _ c hc ↦ ?_) z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc ⊢
  rw [map_mul, hc, map_mul, map_mul, bmapS, bmapS, bmapS, map_ι, map_ι, map_ι, bmap_comp]

/-- If `1 ⊗ p` has degree zero for the parameters `𝓑`, then it has degree zero for the parameters
`𝓑'`. -/
theorem lmap_mem_of_hom {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} (φ : CdgaHom 𝓑 𝓑') {p : W →ₗ[A] M}
    (hp : ∀ i, ∀ x ∈ (𝓦.tensor 𝓑).gr i, lmap 𝓑 (𝓦 := 𝓦) (𝓜 := 𝓜) p x ∈ (𝓜.tensor 𝓑).gr i) (i : ℤ)
    (y : TMod 𝓑' 𝓦) (hy : y ∈ (𝓦.tensor 𝓑').gr i) :
    lmap 𝓑' (𝓦 := 𝓦) (𝓜 := 𝓜) p y ∈ (𝓜.tensor 𝓑').gr i := by
  refine tensor_mod_induction (p := fun y ↦ lmap 𝓑' (𝓦 := 𝓦) (𝓜 := 𝓜) p y ∈ (𝓜.tensor 𝓑').gr i)
    (by rw [map_zero]; exact zero_mem _) (fun x y h h' ↦ by rw [map_add]; exact add_mem h h')
    (fun r x h ↦ by
      rw [← LinearMap.coe_restrictScalars k, map_smul]
      exact Submodule.smul_mem _ r h) (fun s t hst b hb x hx ↦ ?_) hy
  have h := bmap_mem φ t _ (hp t _ (tmk_one_mem hx))
  rw [lmap_tmk, bmap_tmk, map_one φ.toAlgHom] at h
  rw [lmap_tmk, ← tm_one_smul_one_tmk, ← hst]
  exact (𝓜.tensor 𝓑').smul_mem (tm_one_mem hb) h

end ParamExt

section StructOver

variable {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M}

/-- The structures of an `L∞`-algebroid on `𝓑 ⊗ 𝓦` whose unary bracket is the differential of
`𝓑 ⊗ 𝓦` and for which `1 ⊗ p` is a strict morphism to the scalar extension `𝓑 ⊗ ℓ`. -/
structure StructOver (𝓑 : Cdga k B) (𝓦 : DGModule 𝓐 W) (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) (p : W →ₗ[A] M) where
  /-- The structure of an `L∞`-algebroid. -/
  s : LInfAlgebroid (𝓦.tensor 𝓑).toGrModule
  q_ι : ∀ x, s.q (ι _ x) = (𝓦.tensor 𝓑).d x
  isStrictHom : IsStrictHom s.toPreLInfAlgebroid (ℓ.tensor 𝓑 hℓ).toPreLInfAlgebroid (lmap 𝓑 p)

variable {ℓ : LInfAlgebroid 𝓜.toGrModule} {hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x} {p : W →ₗ[A] M}

namespace StructOver

theorem Q_tm_one (s : StructOver 𝓑 𝓦 ℓ hℓ p) (b : B) (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) :
    s.s.Q (tm 𝓑 𝓐 b 1) z = counit (𝓦.toGrModule.tensor 𝓑).gr z • tm 𝓑 𝓐 (𝓑.d b) 1 := by
  refine (s.isStrictHom.map_Q _ z).trans ((ParamExt.tensor_Q_tm_one ℓ hℓ b _).trans ?_)
  exact congrArg (· • tm 𝓑 𝓐 (𝓑.d b) 1) (GSym.counit_map s.isStrictHom.map_mem z)

theorem bLeib (s : StructOver 𝓑 𝓦 ℓ hℓ p) : ParamExt.BLeib (𝓦 := 𝓦.toGrModule) s.s.q :=
  ParamExt.bLeib_of_pre (𝓦 := 𝓦.toGrModule) s.Q_tm_one

/-- A structure is determined by its brackets on the words of `𝓦`. -/
theorem ext_incS {s t : StructOver 𝓑 𝓦 ℓ hℓ p}
    (h : ∀ c, s.s.q (incS 𝓑 𝓦.toGrModule c) = t.s.q (incS 𝓑 𝓦.toGrModule c)) : s = t := by
  have hQ : s.s.Q = t.s.Q := LinearMap.ext fun a ↦ LinearMap.ext fun z ↦
    (s.isStrictHom.map_Q a z).trans (t.isStrictHom.map_Q a z).symm
  have hs : s.s = t.s := LInfAlgebroid.eq_of_q_of_Q (ParamExt.bracket_ext_id s.bLeib t.bLeib h) hQ
  obtain ⟨s, _, _⟩ := s
  obtain ⟨t, _, _⟩ := t
  dsimp only at hs
  subst hs
  rfl

/-- The image of the brackets of a structure, without the higher Jacobi identities. -/
theorem exists_map_pre (φ : CdgaHom 𝓑 𝓑') (s : StructOver 𝓑 𝓦 ℓ hℓ p) :
    ∃ t : PreLInfAlgebroid (𝓦.toGrModule.tensor 𝓑'),
      (∀ i, ∀ b ∈ 𝓑'.gr i, ∀ x, t.q (ι (𝓦.toGrModule.tensor 𝓑').gr (tmk 𝓑' 𝓦.toGrModule b x)) =
        tmk 𝓑' 𝓦.toGrModule (𝓑'.d b) x + i.negOnePow • tm 𝓑' 𝓐 b 1 •
          bmap 𝓦.toGrModule φ (s.s.q (incS 𝓑 𝓦.toGrModule (ι 𝓦.gr x)))) ∧
      (∀ z, t.q (bmapS 𝓦.toGrModule φ z) = bmap 𝓦.toGrModule φ (s.s.q z)) ∧
      IsStrictHom (𝓦 := 𝓦.toGrModule.tensor 𝓑') (𝓜 := 𝓜.toGrModule.tensor 𝓑') t
        (ℓ.tensor 𝓑' hℓ).toPreLInfAlgebroid (lmap 𝓑' p) := by
  let V : GrModule 𝓐 W := 𝓦.toGrModule
  let N : GrModule 𝓐 M := 𝓜.toGrModule
  let ℓ' : LInfAlgebroid (N.tensor 𝓑') := ℓ.tensor 𝓑' hℓ
  have hℓb : ∀ b z, ℓ'.Q (tm 𝓑' 𝓐 b 1) z = counit (N.tensor 𝓑').gr z • tm 𝓑' 𝓐 (𝓑'.d b) 1 :=
    ParamExt.tensor_Q_tm_one ℓ hℓ
  have hm : ∀ i, ∀ x ∈ (V.tensor 𝓑').gr i,
      ((lmap 𝓑' (𝓦 := V) (𝓜 := N) p).restrictScalars k) x ∈ (N.tensor 𝓑').gr i :=
    ParamExt.lmap_mem_of_hom φ s.isStrictHom.map_mem
  let P : GSym (V.tensor 𝓑').gr →ₐ[k] GSym (N.tensor 𝓑').gr :=
    GSym.map ((lmap 𝓑' (𝓦 := V) (𝓜 := N) p).restrictScalars k) hm
  let P₀ : GSym (V.tensor 𝓑).gr →ₐ[k] GSym (N.tensor 𝓑).gr :=
    GSym.map ((lmap 𝓑 (𝓦 := V) (𝓜 := N) p).restrictScalars k) s.isStrictHom.map_mem
  have hPι : ∀ y c, P (ι (V.tensor 𝓑').gr y * c) =
      ι (N.tensor 𝓑').gr (lmap 𝓑' (𝓦 := V) (𝓜 := N) p y) * P c := fun y c ↦ by
    rw [map_mul]
    exact congrArg (· * P c) (map_ι _ hm y)
  have hPP : ∀ z, P (bmapS V φ z) = bmapS N φ (P₀ z) := fun z ↦ by
    refine LinearMap.congr_fun (f := P.toLinearMap ∘ₗ (bmapS V φ).toLinearMap)
      (g := (bmapS N φ).toLinearMap ∘ₗ P₀.toLinearMap)
      (GSym.hom_ext (by simp) fun i x _ c hc ↦ ?_) z
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc ⊢
    rw [map_mul, map_mul, map_mul, map_mul, hc]
    refine congrArg (· * _) ?_
    rw [bmapS, map_ι, map_ι, map_ι, bmapS, map_ι]
    exact congrArg _ (lmap_bmap φ p x)
  have hPi : ∀ c, P (incS 𝓑' V c) = bmapS N φ (P₀ (incS 𝓑 V c)) := fun c ↦ by
    rw [← hPP, bmapS_incS]
  have hPgr : ∀ {i c}, c ∈ GSym.gr (V.tensor 𝓑').gr i → P c ∈ GSym.gr (N.tensor 𝓑').gr i :=
    fun hc ↦ map_mem_wt _ hm _ hc
  -- the anchors
  let Q : TAlg 𝓑' 𝓐 →ₗ[k] GSym (V.tensor 𝓑').gr →ₗ[k] TAlg 𝓑' 𝓐 := ℓ'.Q.compl₂ P.toLinearMap
  have hQP : ∀ a c, Q a c = ℓ'.Q a (P c) := fun _ _ ↦ rfl
  have hQ1 : ∀ i, ∀ a ∈ (𝓑'.tensor 𝓐).gr i,
      IsHomog (GSym.gr (V.tensor 𝓑').gr) (𝓑'.tensor 𝓐).gr (i + 1) (Q a) :=
    fun i a ha l c hc ↦ ℓ'.isHomog_Q ha l _ (hPgr hc)
  have hQ2 : ∀ i j, ∀ a ∈ (𝓑'.tensor 𝓐).gr i, ∀ b ∈ (𝓑'.tensor 𝓐).gr j, ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c) :=
    fun i j a ha b hb c ↦ ℓ'.Q_mul ha hb _
  have hQ3 : ∀ j, ∀ b ∈ (𝓑'.tensor 𝓐).gr j, IsLin (V.tensor 𝓑') (j + 1) (Q b) :=
    fun j b hb i a ha x c ↦ by
      rw [hQP, hQP, hPι, hPι, map_smul]
      exact ℓ'.isLin_Q hb ha _ _
  have hQb : ∀ b z, Q (tm 𝓑' 𝓐 b 1) z = counit (V.tensor 𝓑').gr z • tm 𝓑' 𝓐 (𝓑'.d b) 1 :=
    fun b z ↦ by
      rw [hQP, hℓb]
      exact congrArg (· • tm 𝓑' 𝓐 (𝓑'.d b) 1) (GSym.counit_map hm z)
  have hQs : ∀ a c, (φ.tensor 𝓐).toAlgHom (s.s.Q (tm 𝓑 𝓐 1 a) (incS 𝓑 V c)) =
      Q (tm 𝓑' 𝓐 1 a) (incS 𝓑' V c) := fun a c ↦ by
    rw [hQP, hPi]
    refine (congrArg _ (s.isStrictHom.map_Q _ _)).trans
      (((ℓ.tensor_bmap φ hℓ).2 (tm 𝓑 𝓐 1 a) (P₀ (incS 𝓑 V c))).symm.trans ?_)
    rw [CdgaHom.tensor_tm, map_one φ.toAlgHom]
  -- the brackets
  obtain ⟨q, hq, hq1, hleib, hqi, hqι⟩ := ParamExt.exists_bracket (𝓦 := V) hQ1 hQ2 hQ3 hQb
    (ψ := bmap V φ ∘ₗ s.s.q ∘ₗ (incS 𝓑 V).toLinearMap)
    (fun i c hc ↦ bmap_mem φ _ _ (s.s.isHomog_q i _ (map_mem_wt _ _ _ hc)))
    (by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
        s.s.q_one, map_zero])
    (fun i a ha j x hx c ↦ by
      have h := s.s.leibniz (ParamExt.one_tm_mem ha) (tmk_one_mem (𝓑 := 𝓑) hx) (incS 𝓑 V c)
      have e₁ : (φ.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 1 a) = tm 𝓑' 𝓐 1 a := by
        rw [CdgaHom.tensor_tm, map_one φ.toAlgHom]
      have e₂ : bmap V φ (tmk 𝓑 V 1 x) = tmk 𝓑' V 1 x := by rw [bmap_tmk, map_one φ.toAlgHom]
      change bmap V φ (s.s.q (incS 𝓑 V (ι 𝓦.gr (a • x) * c))) = i.negOnePow • tm 𝓑' 𝓐 1 a •
        bmap V φ (s.s.q (incS 𝓑 V (ι 𝓦.gr x * c))) +
          Q (tm 𝓑' 𝓐 1 a) (incS 𝓑' V (sg (GSym.gr 𝓦.gr) j c)) • tmk 𝓑' V 1 x
      rw [ParamExt.incS_ι_mul, ParamExt.incS_ι_mul, ← ParamExt.one_tm_smul_one_tmk]
      refine (congrArg _ h).trans ?_
      rw [map_add, map_units_smul, bmap_smul, bmap_smul, e₁, e₂, ← hQs, ParamExt.incS_sg])
  have hqb : ParamExt.BLeib q :=
    ParamExt.bLeib_of_leibAt (fun i b hb ↦ hleib i _ (ParamExt.tm_one_mem hb)) hQb
  have hℓq : ParamExt.BLeib (𝓦 := N) ℓ'.q := ParamExt.bLeib_of_pre (𝓦 := N) hℓb
  have hpq : ∀ z, (lmap 𝓑' (𝓦 := V) (𝓜 := N) p).restrictScalars k (q z) = ℓ'.q (P z) := by
    refine ParamExt.bracket_ext (φ := .id 𝓑') hm
      (fun b x ↦ (ParamExt.tm_one_smul_one_tmk b (p x)).symm) hqb hℓq fun c ↦ ?_
    rw [hqi]
    change lmap 𝓑' (𝓦 := V) (𝓜 := N) p (bmap V φ (s.s.q (incS 𝓑 V c))) = ℓ'.q (P (incS 𝓑' V c))
    rw [lmap_bmap, hPi]
    exact (congrArg _ (s.isStrictHom.map_q _)).trans ((ℓ.tensor_bmap φ hℓ).1 _).symm
  refine ⟨{ q := q
            Q := Q
            isHomog_q := hq
            q_one := hq1
            isHomog_Q := fun ha ↦ hQ1 _ _ ha
            Q_one := fun a ↦ by rw [hQP, map_one, ℓ'.Q_one]
            Q_mul := fun ha hb ↦ hQ2 _ _ _ ha _ hb
            isLin_Q := fun hb ↦ hQ3 _ _ hb
            leibniz := fun ha hx ↦ hleib _ _ ha _ _ hx
            Q_Q := fun {i a} ha c ↦ ?_ }, hqι, fun z ↦ ?_, ⟨hm, hpq, hQP⟩⟩
  · have h1 : ins (Q a) Q c = ins (ℓ'.Q a) ℓ'.Q (P c) :=
      ins_map _ hm .id .id (fun _ ↦ rfl) (fun _ _ ↦ rfl) c
    have h2 : P (coder q c) = coder ℓ'.q (P c) := map_coder _ hm hpq c
    rw [h1, hQP, h2]
    exact ℓ'.Q_Q ha _
  · refine (ParamExt.bracket_ext (φ := φ) (bmap_mem φ) (ParamExt.bmap_tmk_eq φ) s.bLeib hqb
      (fun c ↦ ?_) z).symm
    exact ((congrArg q (bmapS_incS φ c)).trans (hqi c)).symm

/-- The image of a structure under a homomorphism of the algebras of parameters. -/
theorem exists_map (φ : CdgaHom 𝓑 𝓑') (s : StructOver 𝓑 𝓦 ℓ hℓ p) :
    ∃ t : StructOver 𝓑' 𝓦 ℓ hℓ p, ∀ z,
      t.s.q (bmapS 𝓦.toGrModule φ z) = bmap 𝓦.toGrModule φ (s.s.q z) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := s.exists_map_pre φ
  have hc : ∀ z, coder t.q (bmapS 𝓦.toGrModule φ z) = bmapS 𝓦.toGrModule φ (coder s.s.q z) :=
    fun z ↦ (map_coder (bmap 𝓦.toGrModule φ) (bmap_mem φ) (fun c ↦ (h₂ c).symm) z).symm
  refine ⟨⟨{ t with jacobi := fun c ↦ ?_ }, fun x ↦ ?_, h₃⟩, h₂⟩
  · refine LinearMap.congr_fun ((ParamExt.parLin_of_isLin t.isLin_jacobiator).eq_zero fun c ↦ ?_) c
    rw [LinearMap.comp_apply, ← bmapS_incS φ, hc, h₂]
    exact (congrArg _ (s.s.jacobi _)).trans (map_zero _)
  · refine LinearMap.congr_fun (f := t.q ∘ₗ ι (𝓦.toGrModule.tensor 𝓑').gr) (g := (𝓦.tensor 𝓑').d)
      (tmk_ext fun i j b hb x _ ↦ ?_) x
    have e : s.s.q (incS 𝓑 𝓦.toGrModule (ι 𝓦.gr x)) = tmk 𝓑 𝓦.toGrModule 1 (𝓦.d x) := by
      refine (congrArg _ (ParamExt.incS_ι x)).trans ((s.q_ι _).trans ?_)
      rw [tensor_d_tmk 𝓦 (ParamExt.one_mem_gr 𝓑), Cdga.d_one, map_zero, LinearMap.zero_apply,
        zero_add, Int.negOnePow_zero, one_smul]
    rw [LinearMap.comp_apply, h₁ i b hb, e, bmap_tmk, map_one φ.toAlgHom,
      ParamExt.tm_one_smul_one_tmk, tensor_d_tmk 𝓦 hb]

/-- The image of a structure under a homomorphism of the algebras of parameters. It is the unique
structure for which `φ ⊗ 1` commutes with the brackets. -/
noncomputable def map (φ : CdgaHom 𝓑 𝓑') (s : StructOver 𝓑 𝓦 ℓ hℓ p) : StructOver 𝓑' 𝓦 ℓ hℓ p :=
  (s.exists_map φ).choose

theorem map_spec (φ : CdgaHom 𝓑 𝓑') (s : StructOver 𝓑 𝓦 ℓ hℓ p)
    (z : GSym (𝓦.tensor 𝓑).gr) :
    (s.map φ).s.q (bmapS 𝓦.toGrModule φ z) = bmap 𝓦.toGrModule φ (s.s.q z) :=
  (s.exists_map φ).choose_spec z

theorem eq_map {φ : CdgaHom 𝓑 𝓑'} {s : StructOver 𝓑 𝓦 ℓ hℓ p} {t : StructOver 𝓑' 𝓦 ℓ hℓ p}
    (h : ∀ z, t.s.q (bmapS 𝓦.toGrModule φ z) = bmap 𝓦.toGrModule φ (s.s.q z)) : t = s.map φ := by
  refine ext_incS fun c ↦ ?_
  rw [← bmapS_incS φ, h, map_spec]

theorem map_id (s : StructOver 𝓑 𝓦 ℓ hℓ p) : s.map (.id 𝓑) = s :=
  (eq_map fun z ↦ (congrArg _ (ParamExt.bmapS_id _ z)).trans (bmap_id _).symm).symm

theorem map_comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑') (s : StructOver 𝓑 𝓦 ℓ hℓ p) :
    s.map (ψ.comp φ) = (s.map φ).map ψ :=
  (eq_map fun z ↦ by
    refine (congrArg _ (ParamExt.bmapS_comp _ ψ φ z)).trans ?_
    rw [map_spec, map_spec, bmap_comp]).symm

end StructOver

end StructOver

section Hom

variable [Algebra ℚ k]

variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}

namespace LInfHom

/-- An `L∞`-morphism of scalar extensions is determined by its values on the words of `𝓦`. -/
theorem ext_incS
    {F G : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid}
    (h : ∀ c, F.F (incS 𝓑 𝓦.toGrModule c) = G.F (incS 𝓑 𝓦.toGrModule c)) : F = G :=
  ext (isLin_tensor_ext F.isLin_F G.isLin_F h)

/-- The coalgebra map of the image of `F` under a homomorphism of the algebras of parameters. -/
theorem expo_bmapS {φ : CdgaHom 𝓑 𝓑'}
    {F : GSym (𝓦.toGrModule.tensor 𝓑).gr →ₗ[k] TMod 𝓑 𝓦'.toGrModule}
    (hF : IsHomog (GSym.gr (𝓦.toGrModule.tensor 𝓑).gr) (𝓦'.toGrModule.tensor 𝓑).gr 0 F)
    (hF1 : F 1 = 0) {G : GSym (𝓦.toGrModule.tensor 𝓑').gr →ₗ[k] TMod 𝓑' 𝓦'.toGrModule}
    (h : ∀ z, G (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F z))
    (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) :
    expo (ℳ := (𝓦'.toGrModule.tensor 𝓑').gr) G (bmapS 𝓦.toGrModule φ z) =
      bmapS 𝓦'.toGrModule φ (expo (ℳ := (𝓦'.toGrModule.tensor 𝓑).gr) F z) := by
  have e : G ∘ₗ (bmapS 𝓦.toGrModule φ).toLinearMap = bmap 𝓦'.toGrModule φ ∘ₗ F := LinearMap.ext h
  refine (expo_map (bmap_mem φ) G z).trans ?_
  refine Eq.trans ?_ (map_expo hF hF1 (bmap 𝓦'.toGrModule φ) (bmap_mem φ) z).symm
  exact congrArg (fun f ↦ expo (ℳ := (𝓦'.toGrModule.tensor 𝓑').gr) f z) e

/-- **Extension of scalars for morphisms.** Let `f` be a system of multilinear maps from `𝓦` to the
scalar extension `𝓑 ⊗ 𝓦'` which is compatible with the brackets and with the anchors of the
elements of `𝓐`. Then `f` extends to an `L∞`-morphism between the scalar extensions. -/
theorem exists_of_incS {f : GSym 𝓦.gr →ₗ[k] TMod 𝓑 𝓦'.toGrModule} (f_one : f 1 = 0)
    (hf : IsHomog (GSym.gr 𝓦.gr) (𝓦'.toGrModule.tensor 𝓑).gr 0 f)
    (hf' : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x c,
      f (ι 𝓦.gr (a • x) * c) = tm 𝓑 𝓐 1 a • f (ι 𝓦.gr x * c))
    (hq : ∀ c, (s'.tensor 𝓑 hs').q (expo (ℳ := (𝓦'.toGrModule.tensor 𝓑).gr) f c) =
      f (coder s.q c))
    (hQ : ∀ a c, (s'.tensor 𝓑 hs').Q (tm 𝓑 𝓐 1 a)
      (expo (ℳ := (𝓦'.toGrModule.tensor 𝓑).gr) f c) = tm 𝓑 𝓐 1 (s.Q a c)) :
    ∃ F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid,
      ∀ c, F.F (incS 𝓑 𝓦.toGrModule c) = f c := by
  let V : GrModule 𝓐 W := 𝓦.toGrModule
  let V' : GrModule 𝓐 W' := 𝓦'.toGrModule
  obtain ⟨-, hsq, hsQ, -⟩ := s.tensor_spec 𝓑 hs
  -- the Taylor coefficients
  obtain ⟨G, hG, hG', hGi⟩ := exists_isLin_tensor (𝓑 := 𝓑) (𝓦 := V) (N := TMod 𝓑 V')
    (𝒩 := (V'.tensor 𝓑).gr) (V'.tensor 𝓑).smul_mem (m := 0) hf
    (fun i a ha x c ↦ by rw [hf' i a ha, zero_mul, Int.negOnePow_zero, one_smul])
  have hG1 : G 1 = 0 := by rw [← map_one (incS 𝓑 V), hGi, f_one]
  have hexp (c) : expo (ℳ := (V'.tensor 𝓑).gr) G (incS 𝓑 V c) =
      expo (ℳ := (V'.tensor 𝓑).gr) f c :=
    (expo_map _ G c).trans
      (congrArg (fun f ↦ expo (ℳ := (V'.tensor 𝓑).gr) f c) (LinearMap.ext hGi))
  -- the anchors
  have hQ₁ : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ z, (s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 1 a) z =
      (s'.tensor 𝓑 hs').Q (tm 𝓑 𝓐 1 a) (expo (ℳ := (V'.tensor 𝓑).gr) G z) := fun i a ha ↦
    LinearMap.congr_fun (isLin_tensor_ext ((s.tensor 𝓑 hs).isLin_Q (ParamExt.one_tm_mem ha))
      (((s'.tensor 𝓑 hs').isLin_Q (ParamExt.one_tm_mem ha)).comp_expo hG hG1 hG') fun c ↦ by
        rw [hsQ, LinearMap.comp_apply, hexp, hQ])
  have hQ' : ∀ a z, (s.tensor 𝓑 hs).Q a z =
      (s'.tensor 𝓑 hs').Q a (expo (ℳ := (V'.tensor 𝓑).gr) G z) := fun a z ↦ by
    refine LinearMap.congr_fun (f := (s.tensor 𝓑 hs).Q.flip z)
      (g := (s'.tensor 𝓑 hs').Q.flip (expo (ℳ := (V'.tensor 𝓑).gr) G z))
      (tm_ext fun i j b hb a ha ↦ ?_) a
    change (s.tensor 𝓑 hs).Q (tm 𝓑 𝓐 b a) z =
      (s'.tensor 𝓑 hs').Q (tm 𝓑 𝓐 b a) (expo (ℳ := (V'.tensor 𝓑).gr) G z)
    rw [← ParamExt.tm_one_mul_one_tm b a,
      ParamExt.anchor_tm_mul (fun _ _ _ h _ h' ↦ (s.tensor 𝓑 hs).Q_mul h h')
        (ParamExt.tensor_Q_tm_one s hs) hb,
      ParamExt.anchor_tm_mul (fun _ _ _ h _ h' ↦ (s'.tensor 𝓑 hs').Q_mul h h')
        (ParamExt.tensor_Q_tm_one s' hs') hb, hQ₁ j a ha, counit_expo hG hG1]
  -- the brackets
  have hD : defect (s.tensor 𝓑 hs) (s'.tensor 𝓑 hs') G = 0 := by
    refine (ParamExt.parLin_of_isLin (𝓦 := V)
      (isLin_defect _ _ hG hG1 hG' hQ')).eq_zero fun c ↦ sub_eq_zero.2 ?_
    refine (congrArg _ (hexp c)).trans ((hq c).trans ?_)
    exact (hGi _).symm.trans (congrArg G (map_coder _ _ (fun c ↦ (hsq c).symm) c))
  exact ⟨⟨G, hG1, hG, hG', fun c ↦ sub_eq_zero.1 (LinearMap.congr_fun hD c), hQ'⟩, hGi⟩

/-- **Change of parameters.** The image of an `L∞`-morphism of scalar extensions under a
homomorphism of the algebras of parameters. -/
theorem exists_map (φ : CdgaHom 𝓑 𝓑')
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    ∃ G : LInfHom (s.tensor 𝓑' hs).toPreLInfAlgebroid (s'.tensor 𝓑' hs').toPreLInfAlgebroid,
      ∀ z, G.F (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F.F z) := by
  let V : GrModule 𝓐 W := 𝓦.toGrModule
  let V' : GrModule 𝓐 W' := 𝓦'.toGrModule
  have h0 : ∀ i : ℤ, (0 * i).negOnePow = 1 := fun i ↦ by rw [zero_mul, Int.negOnePow_zero]
  have e₁ : ∀ a, (φ.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 1 a) = tm 𝓑' 𝓐 1 a := fun a ↦ by
    rw [CdgaHom.tensor_tm, map_one φ.toAlgHom]
  have hexp (c) : expo (ℳ := (V'.tensor 𝓑').gr) (bmap V' φ ∘ₗ F.F ∘ₗ (incS 𝓑 V).toLinearMap) c =
      bmapS V' φ (expo (ℳ := (V'.tensor 𝓑).gr) F.F (incS 𝓑 V c)) :=
    (expo_map (G := bmap V' φ ∘ₗ F.F) _ c).symm.trans
      (map_expo F.isHomog_F F.F_one (bmap V' φ) (bmap_mem φ) _).symm
  obtain ⟨G, hG⟩ := exists_of_incS (𝓑 := 𝓑') (hs := hs) (hs' := hs')
    (f := bmap V' φ ∘ₗ F.F ∘ₗ (incS 𝓑 V).toLinearMap)
    (by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, F.F_one,
        map_zero])
    (fun i c hc ↦ bmap_mem φ _ _ (F.isHomog_F i _ (map_mem_wt _ _ _ hc)))
    (fun i a ha x c ↦ by
      change bmap V' φ (F.F (incS 𝓑 V (ι V.gr (a • x) * c))) =
        tm 𝓑' 𝓐 1 a • bmap V' φ (F.F (incS 𝓑 V (ι V.gr x * c)))
      rw [ParamExt.incS_ι_mul, ParamExt.incS_ι_mul, ← ParamExt.one_tm_smul_one_tmk,
        F.isLin_F (ParamExt.one_tm_mem ha), h0, one_smul, bmap_smul, e₁])
    (fun c ↦ by
      rw [hexp]
      refine ((s'.tensor_bmap φ hs').1 _).trans (congrArg (bmap V' φ) ((F.map_q _).trans ?_))
      exact congrArg F.F (map_coder _ _ (fun c ↦ ((s.tensor_spec 𝓑 hs).2.1 c).symm) c).symm)
    (fun a c ↦ by
      rw [hexp, ← e₁, ← e₁, ← (s.tensor_spec 𝓑 hs).2.2.1, F.map_Q]
      exact (s'.tensor_bmap φ hs').2 _ _)
  refine ⟨G, fun z ↦ LinearMap.congr_fun (f := G.F ∘ₗ (bmapS V φ).toLinearMap)
    (g := bmap V' φ ∘ₗ F.F) (ParamExt.ParLin.ext (ρ := ParamExt.parAct 𝓐 (TMod 𝓑' V') φ) (m := 0)
      (fun i b hb x c ↦ ?_) (fun i b hb x c ↦ ?_) fun c ↦ ?_) z⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul (bmapS V φ), map_mul (bmapS V φ), bmapS, map_ι, map_ι,
      ParamExt.bmap_tmk_eq φ b x, G.isLin_F (ParamExt.tm_one_mem (φ.map_mem hb)),
      ParamExt.parAct_apply]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ParamExt.tm_one_smul_one_tmk b x,
      F.isLin_F (ParamExt.tm_one_mem hb), map_units_smul, bmap_smul, CdgaHom.tensor_tm,
      ParamExt.parAct_apply]
  · exact (congrArg G.F (bmapS_incS φ c)).trans (hG c)

/-- The image of an `L∞`-morphism under a homomorphism of the algebras of parameters is
determined by the property in `LInfHom.exists_map`. -/
theorem eq_of_bmapS {φ : CdgaHom 𝓑 𝓑'}
    {F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid}
    {G G' : LInfHom (s.tensor 𝓑' hs).toPreLInfAlgebroid (s'.tensor 𝓑' hs').toPreLInfAlgebroid}
    (h : ∀ z, G.F (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F.F z))
    (h' : ∀ z, G'.F (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F.F z)) : G = G' :=
  ext_incS fun c ↦ by rw [← bmapS_incS φ, h, h']

/-- The image of an `L∞`-morphism of scalar extensions under a homomorphism of the algebras of
parameters. -/
noncomputable def map (φ : CdgaHom 𝓑 𝓑')
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    LInfHom (s.tensor 𝓑' hs).toPreLInfAlgebroid (s'.tensor 𝓑' hs').toPreLInfAlgebroid :=
  (exists_map φ F).choose

theorem map_spec (φ : CdgaHom 𝓑 𝓑')
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid)
    (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) :
    (F.map φ).F (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F.F z) :=
  (exists_map φ F).choose_spec z

/-- An `L∞`-morphism which has the property in `LInfHom.map_spec` is the image. -/
theorem map_eq {φ : CdgaHom 𝓑 𝓑'}
    {F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid}
    {G : LInfHom (s.tensor 𝓑' hs).toPreLInfAlgebroid (s'.tensor 𝓑' hs').toPreLInfAlgebroid}
    (h : ∀ z, G.F (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F.F z)) : F.map φ = G :=
  eq_of_bmapS (F.map_spec φ) h

theorem map_id
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    F.map (.id 𝓑) = F :=
  map_eq fun z ↦ by rw [ParamExt.bmapS_id, bmap_id]

theorem map_comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑')
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    F.map (ψ.comp φ) = (F.map φ).map ψ :=
  map_eq fun z ↦ by rw [ParamExt.bmapS_comp, bmap_comp, map_spec, map_spec]

end LInfHom

variable {𝓜 : DGModule 𝓐 M}

/-- The `L∞`-morphisms `F : 𝓑 ⊗ s → 𝓑 ⊗ s'` over `𝓑 ⊗ 𝓜`: the composition of `F` with `1 ⊗ p'` is
`1 ⊗ p` in arity one and zero in the other arities. -/
structure HomOver (𝓑 : Cdga k B) (s : LInfAlgebroid 𝓦.toGrModule)
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) (s' : LInfAlgebroid 𝓦'.toGrModule)
    (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x) (𝓜 : DGModule 𝓐 M) (p : W →ₗ[A] M)
    (p' : W' →ₗ[A] M) where
  /-- The `L∞`-morphism. -/
  F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid
  comp_eq : ∀ z, lmap 𝓑 (𝓜 := 𝓜.toGrModule) p' (F.F z) =
    lmap 𝓑 (𝓜 := 𝓜.toGrModule) p (letter _ z)

variable {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}

namespace HomOver

theorem ext {F G : HomOver 𝓑 s hs s' hs' 𝓜 p p'} (h : F.F = G.F) : F = G := by
  cases F
  cases G
  dsimp only at h
  subst h
  rfl

theorem ext_incS {F G : HomOver 𝓑 s hs s' hs' 𝓜 p p'}
    (h : ∀ c, F.F.F (incS 𝓑 𝓦.toGrModule c) = G.F.F (incS 𝓑 𝓦.toGrModule c)) : F = G :=
  ext (LInfHom.ext_incS h)

/-- The image of a morphism over `𝓑 ⊗ 𝓜` under a homomorphism of the algebras of parameters. -/
noncomputable def map (φ : CdgaHom 𝓑 𝓑') (F : HomOver 𝓑 s hs s' hs' 𝓜 p p') :
    HomOver 𝓑' s hs s' hs' 𝓜 p p' where
  F := F.F.map φ
  comp_eq z := by
    let V : GrModule 𝓐 W := 𝓦.toGrModule
    let V' : GrModule 𝓐 W' := 𝓦'.toGrModule
    let N : GrModule 𝓐 M := 𝓜.toGrModule
    have h0 : ∀ i : ℤ, (0 * i).negOnePow = 1 := fun i ↦ by rw [zero_mul, Int.negOnePow_zero]
    refine LinearMap.congr_fun
      (f := (lmap 𝓑' (𝓦 := V') (𝓜 := N) p').restrictScalars k ∘ₗ (F.F.map φ).F)
      (g := (lmap 𝓑' (𝓦 := V) (𝓜 := N) p).restrictScalars k ∘ₗ letter (V.tensor 𝓑').gr)
      (ParamExt.ParLin.ext (ρ := ParamExt.parAct 𝓐 (TMod 𝓑' N) (.id 𝓑')) (m := 0)
        (fun i b hb x c ↦ ?_) (fun i b hb x c ↦ ?_) fun c ↦ ?_) z
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ParamExt.tm_one_smul_one_tmk b x,
        (F.F.map φ).isLin_F (ParamExt.tm_one_mem hb), h0, one_smul, one_smul,
        ParamExt.parAct_id_apply]
      exact map_smul (lmap 𝓑' (𝓦 := V') (𝓜 := N) p') _ _
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, letter_ι_mul, letter_ι_mul, map_smul,
        map_smul, h0, one_smul, map_smul, ParamExt.parAct_id_apply]
      exact congrArg _ (ParamExt.tm_one_smul_one_tmk b (p x)).symm
    · change lmap 𝓑' (𝓦 := V') (𝓜 := N) p' ((F.F.map φ).F (incS 𝓑' V c)) =
        lmap 𝓑' (𝓦 := V) (𝓜 := N) p (letter (V.tensor 𝓑').gr (incS 𝓑' V c))
      have h := F.comp_eq (incS 𝓑 V c)
      have h' : letter (V.tensor 𝓑).gr (incS 𝓑 V c) = tmk 𝓑 V 1 (letter V.gr c) :=
        ParamExt.incS_letter c
      rw [ParamExt.incS_letter, ← bmapS_incS φ, F.F.map_spec, lmap_bmap]
      refine (congrArg _ (h.trans (congrArg _ h'))).trans ?_
      rw [lmap_tmk, lmap_tmk, bmap_tmk, map_one φ.toAlgHom]

/-- The Taylor coefficients of the image commute with the homomorphism of the algebras of
parameters. -/
theorem map_spec (φ : CdgaHom 𝓑 𝓑') (F : HomOver 𝓑 s hs s' hs' 𝓜 p p')
    (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) :
    (F.map φ).F.F (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F.F.F z) :=
  F.F.map_spec φ z

/-- A morphism over `𝓑' ⊗ 𝓜` which has the property in `HomOver.map_spec` is the image. -/
theorem map_eq {φ : CdgaHom 𝓑 𝓑'} {F : HomOver 𝓑 s hs s' hs' 𝓜 p p'}
    {G : HomOver 𝓑' s hs s' hs' 𝓜 p p'}
    (h : ∀ z, G.F.F (bmapS 𝓦.toGrModule φ z) = bmap 𝓦'.toGrModule φ (F.F.F z)) : F.map φ = G :=
  ext (LInfHom.map_eq h)

theorem map_id (F : HomOver 𝓑 s hs s' hs' 𝓜 p p') : F.map (.id 𝓑) = F :=
  ext F.F.map_id

theorem map_comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑') (F : HomOver 𝓑 s hs s' hs' 𝓜 p p') :
    F.map (ψ.comp φ) = (F.map φ).map ψ :=
  ext (F.F.map_comp ψ φ)

end HomOver

end Hom

end HolFol
