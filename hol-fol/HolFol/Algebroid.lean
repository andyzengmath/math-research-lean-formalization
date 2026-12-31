module

public import HolFol.Coder
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# `L∞`-algebroids over a graded-commutative dg algebra

* `HolFol.Cdga k A`: the structure of a graded-commutative dg algebra on `A`, graded by `ℤ`, with a
  differential of degree one;
* `HolFol.GrModule 𝓐 W`, `HolFol.DGModule 𝓐 W`: graded and dg modules;
* `HolFol.LInfAlgebroid 𝓦`: the structure of an `L∞`-algebroid on the graded module `𝓦` over `𝓐`, in
  the shifted convention.

## The shifted convention

If `E` is a graded module, then `W = E[1]` is the same module with `W ^ i = E ^ (i + 1)` and the
action `a • s x = (-1) ^ |a| s (a x)`. The brackets of an `L∞`-algebroid on `E` are encoded by one
linear map `q : GSym 𝓦.gr → W` of degree one. Its restriction to words with `n` letters is the
shifted `n`-ary bracket. The anchor, together with the differential of `A`, is encoded by the
Chevalley–Eilenberg differential of functions `Q : A → Hom (GSym 𝓦.gr, A)`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym

/-- A graded-commutative dg algebra over `k`: a `ℤ`-grading of `A` for which
`a b = (-1) ^ (|a| |b|) b a`, and a derivation `d` of degree one with `d ∘ d = 0`. -/
structure Cdga (k A : Type*) [CommRing k] [Ring A] [Algebra k A] where
  /-- The homogeneous parts. -/
  gr : ℤ → Submodule k A
  /-- The algebra is the direct sum of its homogeneous parts. -/
  [gradedAlgebra : GradedAlgebra gr]
  /-- The differential. -/
  d : A →ₗ[k] A
  comm : ∀ {i j a b}, a ∈ gr i → b ∈ gr j → a * b = (i * j).negOnePow • (b * a)
  d_mem : ∀ {i a}, a ∈ gr i → d a ∈ gr (i + 1)
  d_mul : ∀ {i a}, a ∈ gr i → ∀ b, d (a * b) = d a * b + i.negOnePow • (a * d b)
  d_d : ∀ a, d (d a) = 0

attribute [instance] Cdga.gradedAlgebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The sign operator of a graded-commutative algebra is multiplicative. -/
theorem Cdga.sg_mul (𝓐 : Cdga k A) (m : ℤ) (a b : A) :
    sg 𝓐.gr m (a * b) = sg 𝓐.gr m a * sg 𝓐.gr m b := by
  induction a using Decomposition.inductionOn 𝓐.gr with
  | zero => simp
  | add a a' h h' => simp only [add_mul, map_add, h, h']
  | @homogeneous i a =>
    have h : sg 𝓐.gr m ∘ₗ LinearMap.mulLeft k (a : A) =
        (m * i).negOnePow • (LinearMap.mulLeft k (a : A) ∘ₗ sg 𝓐.gr m) :=
      hom_ext_of_mem (𝒲 := 𝓐.gr) fun j b hb ↦ by
        rw [LinearMap.comp_apply, LinearMap.mulLeft_apply,
          sg_apply (SetLike.mul_mem_graded a.2 hb), LinearMap.smul_apply, LinearMap.comp_apply,
          sg_apply hb, map_units_smul, negOnePow_smul_smul, LinearMap.mulLeft_apply]
        congr 1; sign
    have h' := LinearMap.congr_fun h b
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply] at h'
    rw [h', sg_apply a.2, smul_mul_assoc]

/-- The dg algebra has no nonzero elements of negative degree. -/
def Cdga.IsNonneg (𝓐 : Cdga k A) : Prop := ∀ i < 0, 𝓐.gr i = ⊥

/-- A graded module over the graded algebra which underlies `𝓐`. -/
structure GrModule (𝓐 : Cdga k A) (W : Type*) [AddCommGroup W] [Module k W] [Module A W] where
  /-- The homogeneous parts. -/
  gr : ℤ → Submodule k W
  /-- The module is the direct sum of its homogeneous parts. -/
  [decomposition : Decomposition gr]
  smul_mem : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ gr j → a • x ∈ gr (i + j)

attribute [instance] GrModule.decomposition

/-- A dg module over `𝓐`. -/
structure DGModule (𝓐 : Cdga k A) (W : Type*) [AddCommGroup W] [Module k W] [Module A W]
    extends GrModule 𝓐 W where
  /-- The differential. -/
  d : W →ₗ[k] W
  d_mem : ∀ {i x}, x ∈ gr i → d x ∈ gr (i + 1)
  d_smul : ∀ {i a}, a ∈ 𝓐.gr i → ∀ x, d (a • x) = 𝓐.d a • x + i.negOnePow • a • d x
  d_d : ∀ x, d (d x) = 0

variable {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- The map `f` of degree `m` on words is multilinear over the graded algebra, that is,
`f (a x, …) = (-1) ^ (m |a|) a f (x, …)`. By symmetry it is enough to require this for the first
letter. -/
def IsLin (𝓦 : GrModule 𝓐 W) (m : ℤ) (f : GSym 𝓦.gr →ₗ[k] N) : Prop :=
  ∀ ⦃i a⦄, a ∈ 𝓐.gr i → ∀ x c,
    f (ι 𝓦.gr (a • x) * c) = (m * i).negOnePow • a • f (ι 𝓦.gr x * c)

/-- The data of an `L∞`-algebroid on the shifted module `W`, without the higher Jacobi identities.

* `q` is the sum of all shifted brackets. On words with `n` letters it is the shifted
  `n`-ary bracket;
* `Q a` is the Chevalley–Eilenberg differential of the function `a`: `Q a 1 = d a`, the value on one
  letter is the anchor, and the values on longer words are the higher anchors. -/
structure PreLInfAlgebroid (𝓦 : GrModule 𝓐 W) where
  /-- The sum of the shifted brackets. -/
  q : GSym 𝓦.gr →ₗ[k] W
  /-- The Chevalley–Eilenberg differential of functions. -/
  Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A
  isHomog_q : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 q
  q_one : q 1 = 0
  isHomog_Q : ∀ {i a}, a ∈ 𝓐.gr i → IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (i + 1) (Q a)
  Q_one : ∀ a, Q a 1 = 𝓐.d a
  /-- `Q` is a derivation. -/
  Q_mul : ∀ {i j a b}, a ∈ 𝓐.gr i → b ∈ 𝓐.gr j → ∀ c,
    Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c)
  /-- The anchors are multilinear over the graded algebra. -/
  isLin_Q : ∀ {j b}, b ∈ 𝓐.gr j → IsLin 𝓦 (j + 1) (Q b)
  /-- The Leibniz rule for the brackets. -/
  leibniz : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr j → ∀ c,
    q (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • a • q (ι 𝓦.gr x * c) + Q a (sg (GSym.gr 𝓦.gr) j c) • x
  /-- The Chevalley–Eilenberg differential has square zero on functions. In arity one this says that
  the anchor is a chain map, and in arity two that the anchor is compatible with the brackets, up to
  the terms with the anchor of arity two. -/
  Q_Q : ∀ {i a}, a ∈ 𝓐.gr i → ∀ c, ins (Q a) Q c + i.negOnePow • Q a (coder q c) = 0

/-- The structure of an `L∞`-algebroid on the shifted module `W`. The equation `q ∘ coder q = 0`
contains all higher Jacobi identities. -/
structure LInfAlgebroid (𝓦 : GrModule 𝓐 W) extends PreLInfAlgebroid 𝓦 where
  jacobi : ∀ c, q (coder q c) = 0

omit [IsScalarTower k A W] in
/-- A structure of an `L∞`-algebroid is determined by its brackets and its anchors. -/
theorem LInfAlgebroid.eq_of_q_of_Q {𝓦 : GrModule 𝓐 W} {s t : LInfAlgebroid 𝓦} (hq : s.q = t.q)
    (hQ : s.Q = t.Q) : s = t := by
  obtain ⟨⟨q, Q⟩, _⟩ := s
  obtain ⟨⟨q', Q'⟩, _⟩ := t
  obtain rfl : q = q' := hq
  obtain rfl : Q = Q' := hQ
  rfl

/-- There are no higher anchors: `Q a` vanishes on words with at least two letters. -/
def PreLInfAlgebroid.StrictAnchor {𝓦 : GrModule 𝓐 W} (s : PreLInfAlgebroid 𝓦) : Prop :=
  ∀ a x y c, s.Q a (ι 𝓦.gr x * (ι 𝓦.gr y * c)) = 0

/-- The Jacobiator of a word whose first letter is `a x`, for homogeneous `a` and `x`. The terms
which contain a value of `Q a` and a bracket with `x` cancel, because the coproduct is graded
cocommutative. The terms which contain `x` as the output letter cancel by `Q_Q`. -/
theorem PreLInfAlgebroid.jacobiator_smul {𝓦 : GrModule 𝓐 W} (s : PreLInfAlgebroid 𝓦) {i j : ℤ}
    {a : A} (ha : a ∈ 𝓐.gr i) {x : W} (hx : x ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    s.q (coder s.q (ι 𝓦.gr (a • x) * c)) = a • s.q (coder s.q (ι 𝓦.gr x * c)) := by
  let L : A →ₗ[k] W →ₗ[k] W := (Algebra.lsmul k k W).toLinearMap
  let Φ₀ : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] W := curry s.q ∘ₗ curry s.q (a • x)
  let Φ₁ : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] W := (curry s.q ∘ₗ curry s.q x).compr₂ (L a)
  let Φ₃ : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] W :=
    ((s.Q ∘ₗ s.Q a ∘ₗ sg (GSym.gr 𝓦.gr) j).compl₂ (sg (GSym.gr 𝓦.gr) j)).compr₂ (L.flip x)
  let Ψ : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] W :=
    i.negOnePow • (L ∘ₗ s.Q a ∘ₗ sg (GSym.gr 𝓦.gr) (j + 1)).compl₂ (curry s.q x)
  have hΦ₀ (u v) : Φ₀ u v = s.q (ι 𝓦.gr (s.q (ι 𝓦.gr (a • x) * u)) * v) := rfl
  have hΦ₁ (u v) : Φ₁ u v = a • s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x * u)) * v) := rfl
  have hΦ₃ (u v) : Φ₃ u v =
    s.Q (s.Q a (sg (GSym.gr 𝓦.gr) j u)) (sg (GSym.gr 𝓦.gr) j v) • x := rfl
  have hΨ (u v) : Ψ u v =
    i.negOnePow • s.Q a (sg (GSym.gr 𝓦.gr) (j + 1) u) • s.q (ι 𝓦.gr x * v) := rfl
  -- The mixed terms cancel.
  have hswap := comul_comm c Ψ (Φ₀ - Φ₁ - Φ₃ + Ψ) fun r t u hu v hv ↦ by
    have hy : s.q (ι 𝓦.gr x * u) ∈ 𝓦.gr (j + r + 1) := s.isHomog_q _ _ (ι_mul_mem_gr hx hu)
    have hb : s.Q a (sg (GSym.gr 𝓦.gr) j u) ∈ 𝓐.gr (r + (i + 1)) :=
      s.isHomog_Q ha _ _ (sg_mem hu j)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, hΦ₀, hΦ₁, hΦ₃, hΨ]
    rw [s.leibniz ha hx, map_add, add_mul, map_add, map_units_smul, Units.smul_def,
      smul_mul_assoc, ← Units.smul_def, map_units_smul, s.leibniz ha hy, s.leibniz hb hx]
    simp only [sg_apply hu, sg_apply hv, map_units_smul, smul_add, smul_assoc, negOnePow_smul_smul]
    rw [negOnePow_congr (a := i + i) (b := 0) (by rw [sub_zero]; exact ⟨i, rfl⟩),
      negOnePow_congr (a := r + (i + 1) + j * r) (b := i + (j + 1) * r + 1) (by
        simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto),
      negOnePow_congr (a := i + (j + r + 1) * t) (b := r * t + (i + (j + 1) * t)) (by
        simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto),
      Int.negOnePow_succ, Int.negOnePow_zero, one_smul, Units.neg_smul]
    abel
  have hsplit : TensorProduct.lift (Φ₀ - Φ₁ - Φ₃ + Ψ) (comul c) =
      TensorProduct.lift Φ₀ (comul c) - TensorProduct.lift Φ₁ (comul c) -
        TensorProduct.lift Φ₃ (comul c) + TensorProduct.lift Ψ (comul c) := by
    simp only [← LinearMap.sub_apply, ← LinearMap.add_apply]
    exact LinearMap.congr_fun (TensorProduct.ext' fun u v ↦ by simp) _
  have h₀ : TensorProduct.lift Φ₀ (comul c) = TensorProduct.lift Φ₁ (comul c) +
      TensorProduct.lift Φ₃ (comul c) := by
    rw [hsplit, add_eq_right, sub_sub, sub_eq_zero] at hswap
    exact hswap
  have h₁ : TensorProduct.lift Φ₁ (comul c) = a • s.q (coder (curry s.q x) c) := by
    rw [apply_coder_eq_lift]
    exact LinearMap.congr_fun (f := TensorProduct.lift Φ₁)
      (g := L a ∘ₗ TensorProduct.lift (curry s.q ∘ₗ curry s.q x))
      (TensorProduct.ext' fun u v ↦ rfl) _
  have h₃ : TensorProduct.lift Φ₃ (comul c) = ins (s.Q a) s.Q (sg (GSym.gr 𝓦.gr) j c) • x := by
    rw [ins, LinearMap.comp_apply, comul_sg_eq_map]
    exact LinearMap.congr_fun (f := TensorProduct.lift Φ₃)
      (g := L.flip x ∘ₗ TensorProduct.lift (s.Q ∘ₗ s.Q a) ∘ₗ
        TensorProduct.map (sg (GSym.gr 𝓦.gr) j) (sg (GSym.gr 𝓦.gr) j))
      (TensorProduct.ext' fun u v ↦ rfl) _
  have hQQ := congr_arg (· • x) (s.Q_Q ha (sg (GSym.gr 𝓦.gr) j c))
  simp only [add_smul, zero_smul, smul_assoc] at hQQ
  have hax : a • x ∈ 𝓦.gr (i + j) := 𝓦.smul_mem ha hx
  rw [coder_ι_mul s.isHomog_q hax, coder_ι_mul s.isHomog_q hx, map_add, map_add, map_units_smul,
    map_units_smul, s.leibniz ha hx, apply_coder_eq_lift s.q (curry s.q (a • x)), h₀, h₁, h₃,
    (isHomog_coder s.isHomog_q).sg_apply, map_units_smul, eq_neg_of_add_eq_zero_left hQQ]
  rw [smul_add, smul_add, smul_assoc, smul_comm a, negOnePow_smul_smul, negOnePow_smul_smul,
    negOnePow_congr (a := 1 * (i + j) + i) (b := 1 * j) (by
      simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto),
    negOnePow_congr (a := 1 * (i + j) + j * 1) (b := i) (by
      simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto)]
  abel

/-- The Jacobiator `q ∘ coder q` is multilinear over the graded algebra. -/
theorem PreLInfAlgebroid.isLin_jacobiator {𝓦 : GrModule 𝓐 W} (s : PreLInfAlgebroid 𝓦) :
    IsLin 𝓦 2 (s.q ∘ₗ coder s.q) := by
  intro i a ha x c
  rw [negOnePow_congr (b := 0) (by rw [sub_zero]; exact even_two_mul i), Int.negOnePow_zero,
    one_smul, LinearMap.comp_apply, LinearMap.comp_apply]
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | homogeneous x => exact s.jacobiator_smul ha x.2 c
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]

end HolFol
