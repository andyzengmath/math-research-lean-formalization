module

public import HolFol.Morphism

/-!
# The Chevalley–Eilenberg algebra

The paper defines a compatible `L∞`-algebroid structure on `E` (Definition `def:dol-linfty`) as a
derivation `Q` of degree one of the completed Chevalley–Eilenberg algebra of `E` with `Q² = 0`. This
algebra is the product of the symmetric powers of the shifted dual of `E`. An `LInfAlgebroid` of
this package consists of the brackets `q` and of the values of the derivation on functions. Here we
construct the derivation from these data and prove for graded projective modules that its square is
zero if and only if the Jacobi identities hold. In this equivalence the brackets and anchors form a
`PreLInfAlgebroid`: the Leibniz rule holds, and the square of the derivation is zero on functions.

The cochains of degree `n` on `𝓦 = E[1]` are the linear maps `φ : GSym 𝓦.gr →ₗ[k] A` which are
homogeneous of degree `n` (`IsHomog`) and multilinear over `𝓐` (`IsLin 𝓦 n φ`). Such a map is a
family of symmetric multilinear maps, one for each number of letters, and infinitely many of them
can be nonzero, as in the completed algebra. The derivation is called `D` here, because `Q` denotes
its values on functions. It is `(D φ) c = ∑ Q (φ c') c'' - (-1) ^ n φ (coder q c)`, where the sum is
over the terms `c' ⊗ c''` of the coproduct of `c`.

* `PreLInfAlgebroid.ceD` is the differential `D`. It has degree one
  (`PreLInfAlgebroid.isHomog_ceD`) and preserves multilinear cochains
  (`PreLInfAlgebroid.isLin_ceD`).
* `cup` is the product of cochains, with the signs of the paper (`cup_comp_letter_ι_mul_ι`), and `D`
  is a derivation of this product (`PreLInfAlgebroid.ceD_cup`).
* The values of `D` on functions are `Q` (`PreLInfAlgebroid.ceD_const`), and for linear cochains the
  displayed formulas of the paper hold (`PreLInfAlgebroid.ceD_comp_letter_ι` and
  `PreLInfAlgebroid.ceD_comp_letter_prod`).
* `LInfAlgebroid.ceD_ceD`: the Jacobi identities imply `D² = 0`.
* `PreLInfAlgebroid.jacobi_of_ceD_ceD`: if `𝓦` is graded projective, then `D² = 0` implies the
  Jacobi identities. So a `PreLInfAlgebroid` is an `L∞`-algebroid if and only if `D² = 0`
  (`PreLInfAlgebroid.exists_lInfAlgebroid_iff`), and `D` determines its brackets and anchors
  (`PreLInfAlgebroid.eq_of_ceD_eq`).
* `LInfHom.ceD_comp_expo` and `LInfHom.cup_comp_expo`: the pullback of cochains along an
  `L∞`-morphism is a map of dg algebras.

The part of `D` which raises the number of letters by `r` is the component `Q_r` of the paper. It
contains the bracket with `r + 1` inputs and the anchor with `r` inputs, and for `r = 0` the
differentials of `E` and `A`. The condition of the paper that `Q_r` vanishes on functions for
`r ≥ 2` is `PreLInfAlgebroid.StrictAnchor`.

We do not formalize the completion and its topology, or the identification of the cochains with the
completed symmetric algebra of the dual, which needs finitely generated modules. In particular we do
not prove that every continuous derivation of that algebra comes from a map `q` and a map `Q`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}

section SumComul

/-! ### Sums over the terms of the coproduct -/

variable {V U X Y : Type*} [AddCommGroup V] [Module k V] {𝒱 : ℤ → Submodule k V} [Decomposition 𝒱]
variable [AddCommGroup U] [Module k U] {𝒰 : ℤ → Submodule k U} [Decomposition 𝒰]
variable [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The sum of `Φ c' c''` over the terms `c' ⊗ c''` of the coproduct of `c`, as a linear map in
`Φ`. -/
private noncomputable def sumComul (c : GSym 𝒱) :
    (GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X) →ₗ[k] X :=
  LinearMap.applyₗ (comul c) ∘ₗ TensorProduct.uncurry (.id k) (GSym 𝒱) (GSym 𝒱) X

private theorem ins_eq_sumComul (f : GSym 𝒱 →ₗ[k] X) (b : X →ₗ[k] GSym 𝒱 →ₗ[k] Y) (c : GSym 𝒱) :
    ins f b c = sumComul c (b ∘ₗ f) := rfl

private theorem sumComul_sub (c : GSym 𝒱) (Φ Ψ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X) :
    sumComul c (Φ - Ψ) = sumComul c Φ - sumComul c Ψ := map_sub (sumComul c) Φ Ψ

private theorem sumComul_units_smul (c : GSym 𝒱) (u : ℤˣ) (Φ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X) :
    sumComul c (u • Φ) = u • sumComul c Φ := map_units_smul (sumComul c) u Φ

/-- It is enough to compare the summands for homogeneous `c'`. -/
private theorem sumComul_congr {Φ Ψ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X}
    (h : ∀ i, ∀ u ∈ gr 𝒱 i, ∀ v, Φ u v = Ψ u v) (c : GSym 𝒱) : sumComul c Φ = sumComul c Ψ :=
  congrArg (sumComul c) (hom_ext_of_mem (𝒲 := gr 𝒱) fun i u hu ↦ LinearMap.ext (h i u hu))

private theorem sumComul_compr₂ (c : GSym 𝒱) (Φ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X) (g : X →ₗ[k] Y) :
    sumComul c (Φ.compr₂ g) = g (sumComul c Φ) :=
  LinearMap.congr_fun (TensorProduct.lift_compr₂ (f := Φ) g) (comul c)

/-- The sum for an element whose coproduct is the image of the coproduct of `c`. -/
private theorem sumComul_of_comul_eq {c' : GSym 𝒰} {c : GSym 𝒱} {f g : GSym 𝒱 →ₗ[k] GSym 𝒰}
    (h : comul c' = TensorProduct.map f g (comul c)) (Φ : GSym 𝒰 →ₗ[k] GSym 𝒰 →ₗ[k] X) :
    sumComul c' Φ = sumComul c ((Φ ∘ₗ f).compl₂ g) := by
  change TensorProduct.lift Φ (comul c') = _
  rw [h]
  exact LinearMap.congr_fun (TensorProduct.lift_comp_map Φ f g) (comul c)

/-- The sum for `coder q c`, by the co-Leibniz rule. -/
private theorem sumComul_coder {q : GSym 𝒱 →ₗ[k] V} (hq : IsHomog (gr 𝒱) 𝒱 1 q) (c : GSym 𝒱)
    (Φ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X) : sumComul (coder q c) Φ = sumComul c (Φ ∘ₗ coder q) +
      sumComul c ((Φ ∘ₗ sg (gr 𝒱) 1).compl₂ (coder q)) := by
  change TensorProduct.lift Φ (comul (coder q c)) = _
  rw [comul_coder hq, map_add]
  exact congrArg₂ (· + ·)
    (LinearMap.congr_fun (TensorProduct.lift_comp_map Φ (coder q) .id) (comul c))
    (LinearMap.congr_fun (TensorProduct.lift_comp_map Φ (sg (gr 𝒱) 1) (coder q)) (comul c))

/-- The sum for a word with first letter `x`: this letter belongs to `c'` or to `c''`. -/
private theorem sumComul_ι_mul {i : ℤ} {x : V} (hx : x ∈ 𝒱 i) (c : GSym 𝒱)
    (Φ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X) : sumComul (ι 𝒱 x * c) Φ =
      sumComul c (Φ ∘ₗ mulι x) + sumComul c (Φ.compl₂ (mulι x) ∘ₗ sg (gr 𝒱) i) := by
  rw [← map_add]
  change TensorProduct.lift Φ (comul (ι 𝒱 x * c)) =
    TensorProduct.lift (Φ ∘ₗ mulι x + Φ.compl₂ (mulι x) ∘ₗ sg (gr 𝒱) i) (comul c)
  rw [comul_ι_mul]
  exact LinearMap.congr_fun (f := TensorProduct.lift Φ ∘ₗ comulStep x)
    (TensorProduct.ext' fun u v ↦ by simp [comulStep_tmul hx]) (comul c)

/-- If only the terms with `c'` of arity zero contribute, then the sum has one term, by the counit
law. -/
private theorem sumComul_of_counit {Φ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X} {g : GSym 𝒱 →ₗ[k] X}
    (h : ∀ u v, Φ u v = counit 𝒱 u • g v) (c : GSym 𝒱) : sumComul c Φ = g c := by
  have h' : TensorProduct.lift Φ =
      g ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒱) (counit 𝒱) :=
    TensorProduct.ext' fun u v ↦ by simp [h]
  exact (LinearMap.congr_fun h' (comul c)).trans (congrArg g (lid_comul c))

/-- The map which sends `u` and `v` to the sum of `B u v' v''` over the terms of the coproduct of
`v`. -/
private noncomputable def sumComulRight (B : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X) :
    GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X :=
  LinearMap.lcomp k X comul ∘ₗ TensorProduct.uncurry (.id k) (GSym 𝒱) (GSym 𝒱) X ∘ₗ B

/-- Coassociativity: a sum which contains a sum over the terms of the coproduct of `c'` is equal to
a sum which contains a sum over the terms of the coproduct of `c''`. -/
private theorem sumComul_assoc {Φ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X}
    {B : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] X} (hΦ : ∀ u, Φ u = sumComul u B) (c : GSym 𝒱) :
    sumComul c Φ = sumComul c (sumComulRight B) := by
  let T : GSym 𝒱 ⊗[k] (GSym 𝒱 ⊗[k] GSym 𝒱) →ₗ[k] X :=
    TensorProduct.lift (TensorProduct.uncurry (.id k) (GSym 𝒱) (GSym 𝒱) X ∘ₗ B)
  have h : TensorProduct.lift Φ =
      T ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒱) comul := by
    refine TensorProduct.ext' fun u w ↦ ?_
    have h' : ∀ t : GSym 𝒱 ⊗[k] GSym 𝒱, TensorProduct.lift B t w =
        T (TensorProduct.assoc k _ _ _ (t ⊗ₜ[k] w)) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_tmul, ha, hb]
    exact (LinearMap.congr_fun (hΦ u) w).trans (h' _)
  have h' : TensorProduct.lift (sumComulRight B) = T ∘ₗ LinearMap.lTensor (GSym 𝒱) comul :=
    TensorProduct.ext' fun u v ↦ rfl
  exact (LinearMap.congr_fun h (comul c)).trans
    ((congrArg T (comul_coassoc c)).trans (LinearMap.congr_fun h' (comul c)).symm)

end SumComul

section Cochains

/-! ### The product of cochains -/

variable {V : Type*} [AddCommGroup V] [Module k V] {𝒱 : ℤ → Submodule k V}

/-- The constant cochain `a`, which vanishes on all words with at least one letter. -/
noncomputable def constCochain (𝒱 : ℤ → Submodule k V) (a : A) : GSym 𝒱 →ₗ[k] A :=
  (counit 𝒱).smulRight a

theorem constCochain_apply (a : A) (c : GSym 𝒱) : constCochain 𝒱 a c = counit 𝒱 c • a := rfl

theorem isHomog_constCochain {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) :
    IsHomog (gr 𝒱) 𝓐.gr i (constCochain 𝒱 a) :=
  isHomog_counit_smulRight ha

variable [Decomposition 𝒱]

/-- The product of the cochains `φ` and `ψ`, where `ψ` has degree `m`: the sum of
`(-1) ^ (m |c'|) φ c' * ψ c''` over the terms `c' ⊗ c''` of the coproduct of `c`. -/
noncomputable def cup (m : ℤ) :
    (GSym 𝒱 →ₗ[k] A) →ₗ[k] (GSym 𝒱 →ₗ[k] A) →ₗ[k] GSym 𝒱 →ₗ[k] A :=
  LinearMap.mk₂ k
    (fun φ ψ ↦ LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (gr 𝒱) m) ψ ∘ₗ comul)
    (fun _ _ _ ↦ by simp only [LinearMap.add_comp, map_add_left, LinearMap.comp_add])
    (fun _ _ _ ↦ by simp only [LinearMap.smul_comp, map_smul_left, LinearMap.comp_smul])
    (fun _ _ _ ↦ by simp only [LinearMap.add_comp, map_add_right, LinearMap.comp_add])
    (fun _ _ _ ↦ by simp only [LinearMap.smul_comp, map_smul_right, LinearMap.comp_smul])

private theorem cup_eq_sumComul (m : ℤ) (φ ψ : GSym 𝒱 →ₗ[k] A) (c : GSym 𝒱) :
    cup m φ ψ c = sumComul c ((LinearMap.mul k A ∘ₗ φ ∘ₗ sg (gr 𝒱) m).compl₂ ψ) :=
  LinearMap.congr_fun (f := LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (gr 𝒱) m) ψ)
    (g := TensorProduct.lift ((LinearMap.mul k A ∘ₗ φ ∘ₗ sg (gr 𝒱) m).compl₂ ψ))
    (TensorProduct.ext' fun _ _ ↦ rfl) (comul c)

/-- The product with a cochain whose values are themselves sums over the terms of the coproduct. -/
private theorem cup_eq_sumComul_right {φ : GSym 𝒱 →ₗ[k] A} {Φ : GSym 𝒱 →ₗ[k] GSym 𝒱 →ₗ[k] A}
    (hφ : ∀ c, φ c = sumComul c Φ) (m : ℤ) (ψ : GSym 𝒱 →ₗ[k] A) (c : GSym 𝒱) :
    cup m φ ψ c = sumComul c (sumComulRight
      (((Φ ∘ₗ sg (gr 𝒱) m).compl₂ (sg (gr 𝒱) m)).compr₂ ((LinearMap.mul k A).compl₂ ψ))) := by
  rw [cup_eq_sumComul]
  refine sumComul_assoc (fun u ↦ ?_) c
  rw [sumComul_compr₂, ← sumComul_of_comul_eq (comul_sg_eq_map m u), ← hφ]
  rfl

private theorem cup_sub_units_smul_left (m : ℤ) (u : ℤˣ) (φ φ' ψ : GSym 𝒱 →ₗ[k] A)
    (c : GSym 𝒱) : cup m (φ - u • φ') ψ c = cup m φ ψ c - u • cup m φ' ψ c := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem cup_sub_units_smul_right (m : ℤ) (u : ℤˣ) (φ ψ ψ' : GSym 𝒱 →ₗ[k] A)
    (c : GSym 𝒱) : cup m φ (ψ - u • ψ') c = cup m φ ψ c - u • cup m φ ψ' c := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The product of a constant cochain `a`, as the left factor, with `ψ` is the multiplication of the
values of `ψ` by `a`. In particular the constant cochain `1` is a left unit, and by `cup_comm` it is
also a right unit for homogeneous cochains. -/
theorem cup_constCochain_left (m : ℤ) (a : A) (ψ : GSym 𝒱 →ₗ[k] A) :
    cup m (constCochain 𝒱 a) ψ = a • ψ := by
  ext c
  rw [cup_eq_sumComul]
  refine sumComul_of_counit (fun u v ↦ ?_) c
  change counit 𝒱 (sg (gr 𝒱) m u) • a * ψ v = counit 𝒱 u • (a * ψ v)
  rw [counit_sg, smul_mul_assoc]

/-- The product of cochains is associative. -/
theorem cup_assoc (m l : ℤ) (φ ψ χ : GSym 𝒱 →ₗ[k] A) :
    cup l (cup m φ ψ) χ = cup (m + l) φ (cup l ψ χ) := by
  ext c
  rw [cup_eq_sumComul_right (cup_eq_sumComul m φ ψ), cup_eq_sumComul]
  refine sumComul_congr (fun r u _ v ↦ ?_) c
  change _ = φ (sg (gr 𝒱) (m + l) u) * cup l ψ χ v
  rw [cup_eq_sumComul, ← LinearMap.mulLeft_apply k, ← sumComul_compr₂]
  refine sumComul_congr (fun t v _ w ↦ ?_) v
  change φ (sg (gr 𝒱) m (sg (gr 𝒱) l u)) * ψ (sg (gr 𝒱) l v) * χ w =
    φ (sg (gr 𝒱) (m + l) u) * (ψ (sg (gr 𝒱) l v) * χ w)
  rw [sg_sg, mul_assoc]

/-- The product of cochains is graded commutative. -/
theorem cup_comm {n m : ℤ} {φ ψ : GSym 𝒱 →ₗ[k] A} (hφ : IsHomog (gr 𝒱) 𝓐.gr n φ)
    (hψ : IsHomog (gr 𝒱) 𝓐.gr m ψ) : cup m φ ψ = (n * m).negOnePow • cup n ψ φ := by
  ext c
  rw [LinearMap.smul_apply, cup_eq_sumComul, cup_eq_sumComul, ← sumComul_units_smul]
  refine comul_comm c _ _ fun i j u hu v hv ↦ ?_
  change φ (sg (gr 𝒱) m u) * ψ v =
    (i * j).negOnePow • (n * m).negOnePow • (ψ (sg (gr 𝒱) n v) * φ u)
  rw [sg_apply hu, sg_apply hv, map_units_smul, map_units_smul, smul_mul_assoc, smul_mul_assoc,
    𝓐.comm (hφ i u hu) (hψ j v hv)]
  simp only [negOnePow_smul_smul]
  congr 1
  koszul_sign

/-- The degree of a product of cochains is the sum of their degrees. -/
theorem isHomog_cup {n m : ℤ} {φ ψ : GSym 𝒱 →ₗ[k] A} (hφ : IsHomog (gr 𝒱) 𝓐.gr n φ)
    (hψ : IsHomog (gr 𝒱) 𝓐.gr m ψ) : IsHomog (gr 𝒱) 𝓐.gr (n + m) (cup m φ ψ) := by
  intro i c hc
  rw [cup_eq_sumComul]
  refine lift_comul_mem_gr hc _ _ fun j l hjl u hu v hv ↦ ?_
  have h := SetLike.mul_mem_graded (hφ j _ (sg_mem hu m)) (hψ l v hv)
  rwa [show j + n + (l + m) = i + (n + m) by rw [← hjl]; ring] at h

/-- The product of two linear cochains on a word with two letters. This is the formula of the paper
for the pairing of `α β` with `x y`, where `β` has degree `m`. -/
theorem cup_comp_letter_ι_mul_ι (m : ℤ) (α β : V →ₗ[k] A) {i j : ℤ} {x y : V} (hx : x ∈ 𝒱 i)
    (hy : y ∈ 𝒱 j) :
    cup m (α ∘ₗ letter 𝒱) (β ∘ₗ letter 𝒱) (ι 𝒱 x * ι 𝒱 y) =
      (m * i).negOnePow • (α x * β y) + (m * j + i * j).negOnePow • (α y * β x) := by
  have h : counit 𝒱 (ι 𝒱 y) = 0 := by simpa using counit_ι_mul (𝒲 := 𝒱) y 1
  rw [cup_eq_sumComul, sumComul_ι_mul hx]
  change TensorProduct.lift _ (comul (ι 𝒱 y)) + TensorProduct.lift _ (comul (ι 𝒱 y)) = _
  rw [comul_ι_eq, map_add, map_add]
  change α (letter 𝒱 (sg (gr 𝒱) m (ι 𝒱 x * ι 𝒱 y))) * β (letter 𝒱 1) +
    α (letter 𝒱 (sg (gr 𝒱) m (ι 𝒱 x * 1))) * β (letter 𝒱 (ι 𝒱 y)) +
    (α (letter 𝒱 (sg (gr 𝒱) m (sg (gr 𝒱) i (ι 𝒱 y)))) * β (letter 𝒱 (ι 𝒱 x * 1)) +
    α (letter 𝒱 (sg (gr 𝒱) m (sg (gr 𝒱) i 1))) * β (letter 𝒱 (ι 𝒱 x * ι 𝒱 y))) = _
  rw [letter_one, map_zero, mul_zero, zero_add, letter_ι_mul x (ι 𝒱 y), h, zero_smul, map_zero,
    mul_zero, add_zero, mul_one, sg_apply (ι_mem_gr hx), sg_sg, sg_apply (ι_mem_gr hy)]
  simp only [map_units_smul, letter_ι, smul_mul_assoc, add_mul]

end Cochains

variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}

theorem isLin_constCochain (n : ℤ) (a : A) : IsLin 𝓦 n (constCochain 𝓦.gr a) := by
  intro i b _ x c
  simp [constCochain_apply]

/-- The product of multilinear cochains is multilinear. -/
theorem isLin_cup {n m : ℤ} {φ ψ : GSym 𝓦.gr →ₗ[k] A} (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ)
    (hφ' : IsLin 𝓦 n φ) (hψ' : IsLin 𝓦 m ψ) : IsLin 𝓦 (n + m) (cup m φ ψ) := by
  intro i a ha x c
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | @homogeneous j x =>
    obtain ⟨x, hx⟩ := x
    rw [cup_eq_sumComul, cup_eq_sumComul, sumComul_ι_mul (𝓦.smul_mem ha hx), sumComul_ι_mul hx,
      smul_eq_mul, mul_add, smul_add]
    simp only [← LinearMap.mulLeft_apply k a, ← sumComul_compr₂, ← sumComul_units_smul]
    refine congrArg₂ (· + ·) (sumComul_congr (fun r u hu v ↦ ?_) c)
      (sumComul_congr (fun r u hu v ↦ ?_) c)
    · change φ (sg (GSym.gr 𝓦.gr) m (ι 𝓦.gr (a • x) * u)) * ψ v = ((n + m) * i).negOnePow •
        (a * (φ (sg (GSym.gr 𝓦.gr) m (ι 𝓦.gr x * u)) * ψ v))
      rw [sg_apply (ι_mul_mem_gr (𝓦.smul_mem ha hx) hu), sg_apply (ι_mul_mem_gr hx hu),
        map_units_smul, map_units_smul, hφ' ha, smul_eq_mul, negOnePow_smul_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, negOnePow_smul_smul, mul_assoc]
      congr 1
      koszul_sign
    · change φ (sg (GSym.gr 𝓦.gr) m (sg (GSym.gr 𝓦.gr) (i + j) u)) * ψ (ι 𝓦.gr (a • x) * v) =
        ((n + m) * i).negOnePow •
          (a * (φ (sg (GSym.gr 𝓦.gr) m (sg (GSym.gr 𝓦.gr) j u)) * ψ (ι 𝓦.gr x * v)))
      rw [sg_sg, sg_sg, sg_apply hu, sg_apply hu, map_units_smul, map_units_smul, hψ' ha,
        smul_eq_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← mul_assoc,
        𝓐.comm (hφ r u hu) ha, smul_mul_assoc, mul_assoc]
      simp only [negOnePow_smul_smul]
      congr 1
      koszul_sign

/-! ### The differential -/

/-- The Chevalley–Eilenberg differential of a cochain `φ` of degree `n`:
`(D φ) c = ∑ Q (φ c') c'' - (-1) ^ n φ (coder q c)`, where the sum is over the terms `c' ⊗ c''` of
the coproduct of `c`. The degree is an argument, because the second sign depends on it. -/
noncomputable def PreLInfAlgebroid.ceD (s : PreLInfAlgebroid 𝓦) (n : ℤ) :
    (GSym 𝓦.gr →ₗ[k] A) →ₗ[k] GSym 𝓦.gr →ₗ[k] A where
  toFun φ := ins φ s.Q - n.negOnePow • (φ ∘ₗ coder s.q)
  map_add' φ ψ := LinearMap.ext fun c ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ins_eq_sumComul, LinearMap.comp_add, map_add, smul_add]
    abel
  map_smul' r φ := LinearMap.ext fun c ↦ by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, ins_eq_sumComul,
      LinearMap.comp_smul, map_smul, smul_sub, RingHom.id_apply, smul_comm r]

namespace PreLInfAlgebroid

variable (s : PreLInfAlgebroid 𝓦) {n m : ℤ} {φ ψ : GSym 𝓦.gr →ₗ[k] A}

theorem ceD_apply (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A) (c : GSym 𝓦.gr) :
    s.ceD n φ c = ins φ s.Q c - n.negOnePow • φ (coder s.q c) := rfl

/-- On a constant cochain `a` the differential is `Q a`. Its part of arity zero is the differential
of `a`, and its part of arity one is the anchor. -/
theorem ceD_const (n : ℤ) (a : A) : s.ceD n (constCochain 𝓦.gr a) = s.Q a := by
  ext c
  have h : ins (constCochain 𝓦.gr a) s.Q c = s.Q a c :=
    sumComul_of_counit (fun u v ↦ by
      change s.Q (counit 𝓦.gr u • a) v = _
      rw [map_smul, LinearMap.smul_apply]) c
  have h' : constCochain 𝓦.gr a (coder s.q c) = 0 := by
    rw [constCochain_apply, counit_coder, zero_smul]
  rw [ceD_apply, h, h', smul_zero, sub_zero]

/-- The differential has degree one. -/
theorem isHomog_ceD (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) :
    IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (n + 1) (s.ceD n φ) := by
  refine .sub (fun i c hc ↦ lift_comul_mem_gr hc _ _ fun j l hjl u hu v hv ↦ ?_) (.units_smul ?_ _)
  · have h := s.isHomog_Q (hφ j u hu) l v hv
    rwa [show l + (j + n + 1) = i + (n + 1) by rw [← hjl]; ring] at h
  · rw [add_comm]
    exact hφ.comp (isHomog_coder s.isHomog_q)

/-! ### The differential preserves multilinear cochains

We compare the terms of `D φ` on the words `(a x) c` and `x c`. The Leibniz rule for the brackets
and the derivation rule for `Q` each give one additional term. These two terms are equal, because
the coproduct is graded cocommutative. -/

/-- The summand of the additional term: `± φ (x u) * Q a v`. -/
private noncomputable def leibnizTerm (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A) (i j : ℤ) (a : A) (x : W) :
    GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] A :=
  (n * i + (n + j) * (i + 1)).negOnePow •
    (LinearMap.mul k A ∘ₗ GSym.curry φ x ∘ₗ sg (GSym.gr 𝓦.gr) (i + 1)).compl₂ (s.Q a)

private theorem leibnizTerm_apply (i j : ℤ) (a : A) (x : W) {r : ℤ} {u : GSym 𝓦.gr}
    (hu : u ∈ GSym.gr 𝓦.gr r) (v : GSym 𝓦.gr) : s.leibnizTerm n φ i j a x u v =
      (n * i + (n + j + r) * (i + 1)).negOnePow • (φ (ι 𝓦.gr x * u) * s.Q a v) := by
  change (n * i + (n + j) * (i + 1)).negOnePow •
    (φ (ι 𝓦.gr x * sg (GSym.gr 𝓦.gr) (i + 1) u) * s.Q a v) = _
  rw [sg_apply hu, mul_smul_comm, map_units_smul, smul_mul_assoc, negOnePow_smul_smul]
  congr 2
  ring

/-- The terms with `Q` for which the first letter is an argument of `φ`. -/
private theorem ins_curry_smul (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) (hφ' : IsLin 𝓦 n φ)
    {i j : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) {x : W} (hx : x ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    ins (GSym.curry φ (a • x)) s.Q c =
      ((n + 1) * i).negOnePow • (a * ins (GSym.curry φ x) s.Q c) +
        sumComul c (s.leibnizTerm n φ i j a x) := by
  rw [ins_eq_sumComul, ins_eq_sumComul, ← LinearMap.mulLeft_apply k a, ← sumComul_compr₂,
    ← sumComul_units_smul, ← map_add]
  refine sumComul_congr (fun r u hu v ↦ ?_) c
  rw [LinearMap.add_apply, LinearMap.add_apply, s.leibnizTerm_apply i j a x hu v]
  change s.Q (φ (ι 𝓦.gr (a • x) * u)) v =
    ((n + 1) * i).negOnePow • (a * s.Q (φ (ι 𝓦.gr x * u)) v) + _
  rw [hφ' ha x u, smul_eq_mul, map_units_smul, LinearMap.smul_apply,
    s.Q_mul ha (hφ _ _ (ι_mul_mem_gr hx hu)), smul_add, negOnePow_smul_smul, negOnePow_smul_smul,
    add_comm]
  congr 2
  · koszul_sign
  · koszul_sign

/-- The terms with `Q` for which the first letter is an argument of `Q`. -/
private theorem ins_mulι_smul (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) {i : ℤ} {a : A}
    (ha : a ∈ 𝓐.gr i) (j : ℤ) (x : W) (c : GSym 𝓦.gr) :
    ins φ (s.Q.compl₂ (mulι (a • x)) ∘ₗ sg 𝓐.gr (i + j)) c =
      i.negOnePow • (a * ins φ (s.Q.compl₂ (mulι x) ∘ₗ sg 𝓐.gr j) c) := by
  rw [ins_eq_sumComul, ins_eq_sumComul, ← LinearMap.mulLeft_apply k a, ← sumComul_compr₂,
    ← sumComul_units_smul]
  refine sumComul_congr (fun r u hu v ↦ ?_) c
  have h := hφ r u hu
  change s.Q (sg 𝓐.gr (i + j) (φ u)) (ι 𝓦.gr (a • x) * v) =
    i.negOnePow • (a * s.Q (sg 𝓐.gr j (φ u)) (ι 𝓦.gr x * v))
  rw [sg_apply h, sg_apply h, map_units_smul, map_units_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, s.isLin_Q h ha, smul_eq_mul, mul_smul_comm, negOnePow_smul_smul,
    negOnePow_smul_smul]
  congr 1
  koszul_sign

/-- The terms with a bracket for which the first letter is an argument of the bracket. -/
private theorem apply_coder_curry_smul (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) (hφ' : IsLin 𝓦 n φ)
    {i j : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) {x : W} (hx : x ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    n.negOnePow • φ (coder (GSym.curry s.q (a • x)) c) =
      ((n + 1) * i).negOnePow • (a * n.negOnePow • φ (coder (GSym.curry s.q x) c)) +
        sumComul c (s.leibnizTerm n φ i j a x) := by
  let Φ : W → GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] A := fun y ↦
    n.negOnePow • (GSym.curry φ ∘ₗ GSym.curry s.q y)
  have hΦ (y : W) : n.negOnePow • φ (coder (GSym.curry s.q y) c) = sumComul c (Φ y) := by
    rw [apply_coder_eq_lift, sumComul_units_smul]
    rfl
  have h : sumComul c (Φ (a • x) - ((n + 1) * i).negOnePow • (Φ x).compr₂ (LinearMap.mulLeft k a)) =
      sumComul c (s.leibnizTerm n φ i j a x) := by
    refine comul_comm c _ _ fun r t u hu v hv ↦ ?_
    have hQ := s.isHomog_Q ha _ _ hu
    rw [s.leibnizTerm_apply i j a x hv u]
    change n.negOnePow • φ (ι 𝓦.gr (s.q (ι 𝓦.gr (a • x) * u)) * v) - ((n + 1) * i).negOnePow •
      (a * n.negOnePow • φ (ι 𝓦.gr (s.q (ι 𝓦.gr x * u)) * v)) = _
    rw [s.leibniz ha hx u, map_add, add_mul, map_add, map_units_smul, smul_mul_assoc,
      map_units_smul, hφ' ha, sg_apply hu, map_units_smul, smul_assoc, map_units_smul,
      smul_mul_assoc, map_units_smul, hφ' hQ, smul_eq_mul, smul_eq_mul, mul_smul_comm, smul_add,
      𝓐.comm hQ (hφ _ _ (ι_mul_mem_gr hx hv))]
    simp only [negOnePow_smul_smul]
    rw [show (n + (i + n * i)).negOnePow = ((n + 1) * i + n).negOnePow by koszul_sign,
      add_sub_cancel_left]
    congr 1
    koszul_sign
  rwa [sumComul_sub, sumComul_units_smul _ ((n + 1) * i).negOnePow, sumComul_compr₂, ← hΦ, ← hΦ,
    sub_eq_iff_eq_add'] at h

/-- The differential of a multilinear cochain is multilinear. -/
theorem isLin_ceD (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) (hφ' : IsLin 𝓦 n φ) :
    IsLin 𝓦 (n + 1) (s.ceD n φ) := by
  intro i a ha x c
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | @homogeneous j x =>
    obtain ⟨x, hx⟩ := x
    have hax := 𝓦.smul_mem ha hx
    rw [ceD_apply, ceD_apply, ins_ι_mul hφ s.Q hax, ins_ι_mul hφ s.Q hx,
      coder_ι_mul s.isHomog_q hax, coder_ι_mul s.isHomog_q hx, map_add, map_add, map_units_smul,
      map_units_smul, smul_add, smul_add, s.ins_curry_smul hφ hφ' ha hx, s.ins_mulι_smul hφ ha,
      s.apply_coder_curry_smul hφ hφ' ha hx, hφ' ha, smul_eq_mul, smul_eq_mul]
    simp only [mul_sub, mul_add, smul_sub, smul_add, mul_smul_comm, negOnePow_smul_smul, one_mul]
    rw [show (n * i + n * j + i).negOnePow = ((n + 1) * i + n * j).negOnePow by koszul_sign,
      show (n + (i + j + n * i)).negOnePow = ((n + 1) * i + (n + j)).negOnePow by koszul_sign]
    abel

/-! ### The differential is a derivation -/

/-- The derivation rule for the part of `D` with `Q`, for the product of a cochain `ψ` with an
element `b` of `A`. The proof exchanges the factors `ψ c'` and `Q b c''`. -/
private theorem ins_smul {p : ℤ} {b : A} (hb : b ∈ 𝓐.gr p)
    (hψ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr m ψ) (c : GSym 𝓦.gr) :
    ins (b • ψ) s.Q c = cup m (s.Q b) ψ c + p.negOnePow • (b * ins ψ s.Q c) := by
  rw [← sub_eq_iff_eq_add, ← LinearMap.mulLeft_apply k b, ins_eq_sumComul, ins_eq_sumComul,
    ← sumComul_compr₂, ← sumComul_units_smul, ← sumComul_sub, cup_eq_sumComul]
  refine comul_comm c _ _ fun r t u hu v hv ↦ ?_
  change s.Q (b * ψ u) v - p.negOnePow • (b * s.Q (ψ u) v) =
    (r * t).negOnePow • (s.Q b (sg (GSym.gr 𝓦.gr) m v) * ψ u)
  rw [s.Q_mul hb (hψ r u hu), add_sub_cancel_right, 𝓐.comm (hψ r u hu) (s.isHomog_Q hb t v hv),
    sg_apply hv, map_units_smul, smul_mul_assoc, negOnePow_smul_smul, negOnePow_smul_smul]
  congr 1
  koszul_sign

/-- The derivation rule for the part of `D` with `Q`. By coassociativity all three terms are sums
over `c' ⊗ c''` which contain a sum over the terms of the coproduct of `c''`. For fixed `c'` the
statement is `ins_smul`, with `b = ± φ c'`. -/
private theorem ins_cup (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ)
    (hψ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr m ψ) (c : GSym 𝓦.gr) :
    ins (cup m φ ψ) s.Q c =
      cup m (ins φ s.Q) ψ c + n.negOnePow • cup (m + 1) φ (ins ψ s.Q) c := by
  have h (u) : s.Q (cup m φ ψ u) = sumComul u
      (((LinearMap.mul k A ∘ₗ φ ∘ₗ sg (GSym.gr 𝓦.gr) m).compl₂ ψ).compr₂ s.Q) := by
    rw [cup_eq_sumComul, sumComul_compr₂]
  rw [ins_eq_sumComul, sumComul_assoc h, cup_eq_sumComul_right (ins_eq_sumComul φ s.Q),
    cup_eq_sumComul, ← sumComul_units_smul, ← map_add]
  refine sumComul_congr (fun r u hu v ↦ ?_) c
  change ins (φ (sg (GSym.gr 𝓦.gr) m u) • ψ) s.Q v =
    sumComul v ((LinearMap.mul k A ∘ₗ s.Q (φ (sg (GSym.gr 𝓦.gr) m u)) ∘ₗ
      sg (GSym.gr 𝓦.gr) m).compl₂ ψ) +
    n.negOnePow • (φ (sg (GSym.gr 𝓦.gr) (m + 1) u) * ins ψ s.Q v)
  rw [← cup_eq_sumComul, s.ins_smul (hφ r _ (sg_mem hu m)) hψ, sg_apply hu, sg_apply hu,
    map_units_smul φ, map_units_smul φ, smul_mul_assoc, smul_mul_assoc, negOnePow_smul_smul,
    negOnePow_smul_smul]
  congr 2
  koszul_sign

/-- The derivation rule for the part of `D` with the brackets. -/
private theorem cup_coder (m : ℤ) (φ ψ : GSym 𝓦.gr →ₗ[k] A) (c : GSym 𝓦.gr) :
    cup m φ ψ (coder s.q c) =
      m.negOnePow • cup m (φ ∘ₗ coder s.q) ψ c + cup (m + 1) φ (ψ ∘ₗ coder s.q) c := by
  rw [cup_eq_sumComul, sumComul_coder s.isHomog_q, cup_eq_sumComul, cup_eq_sumComul,
    ← sumComul_units_smul]
  refine congrArg₂ (· + ·) (sumComul_congr (fun r u _ v ↦ ?_) c)
    (sumComul_congr (fun r u _ v ↦ ?_) c)
  · change φ (sg (GSym.gr 𝓦.gr) m (coder s.q u)) * ψ v =
      m.negOnePow • (φ (coder s.q (sg (GSym.gr 𝓦.gr) m u)) * ψ v)
    rw [(isHomog_coder s.isHomog_q).sg_apply, map_units_smul, smul_mul_assoc, mul_one]
  · change φ (sg (GSym.gr 𝓦.gr) m (sg (GSym.gr 𝓦.gr) 1 u)) * ψ (coder s.q v) =
      φ (sg (GSym.gr 𝓦.gr) (m + 1) u) * ψ (coder s.q v)
    rw [sg_sg]

/-- **The differential is a derivation of degree one**: `D (φ ψ) = D φ ψ + (-1) ^ |φ| φ D ψ`. -/
theorem ceD_cup (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) (hψ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr m ψ) :
    s.ceD (n + m) (cup m φ ψ) =
      cup m (s.ceD n φ) ψ + n.negOnePow • cup (m + 1) φ (s.ceD m ψ) := by
  ext c
  have h : cup m (s.ceD n φ) ψ c =
      cup m (ins φ s.Q) ψ c - n.negOnePow • cup m (φ ∘ₗ coder s.q) ψ c :=
    cup_sub_units_smul_left m _ _ _ ψ c
  have h' : cup (m + 1) φ (s.ceD m ψ) c =
      cup (m + 1) φ (ins ψ s.Q) c - m.negOnePow • cup (m + 1) φ (ψ ∘ₗ coder s.q) c :=
    cup_sub_units_smul_right (m + 1) _ φ _ _ c
  rw [ceD_apply, s.ins_cup hφ hψ, s.cup_coder, LinearMap.add_apply, LinearMap.smul_apply, h, h',
    smul_add, smul_sub, negOnePow_smul_smul, negOnePow_smul_smul,
    show (n + m + m).negOnePow = n.negOnePow by koszul_sign]
  abel

/-! ### The differential of a linear cochain -/

/-- The differential of a linear cochain `α` of degree `n` on one letter. This is the formula of the
paper for the component `Q₀`. -/
theorem ceD_comp_letter_ι (n : ℤ) (α : W →ₗ[k] A) (x : W) :
    s.ceD n (α ∘ₗ letter 𝓦.gr) (ι 𝓦.gr x) =
      𝓐.d (α x) - n.negOnePow • α (s.q (ι 𝓦.gr x)) := by
  have h : ins (α ∘ₗ letter 𝓦.gr) s.Q (ι 𝓦.gr x) = 𝓐.d (α x) := by
    rw [ins, LinearMap.comp_apply, comul_ι_eq, map_add]
    simp [s.Q_one]
  rw [ceD_apply, h, LinearMap.comp_apply, letter_coder]

/-- The differential of functions vanishes on the constants. -/
theorem Q_algebraMap (r : k) : s.Q (algebraMap k A r) = 0 := by
  have h : s.Q 1 = 0 := LinearMap.ext fun c ↦ by
    have h := s.Q_mul (SetLike.one_mem_graded 𝓐.gr) (SetLike.one_mem_graded 𝓐.gr) c
    rw [one_mul, one_mul, zero_mul, Int.negOnePow_zero, one_smul] at h
    exact left_eq_add.1 h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

/-- A map which splits off one letter vanishes on a word if it vanishes for all letters of the
word. -/
private theorem symm_prod_eq_zero {X : Type*} [AddCommGroup X] [Module k X]
    {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X} {xs : List W}
    (hxs : ∀ x ∈ xs, SetLike.IsHomogeneousElem 𝓦.gr x) (hG : ∀ x ∈ xs, G x = 0) :
    symm G (xs.map (ι 𝓦.gr)).prod = 0 := by
  induction xs generalizing G with
  | nil => exact symm_one G
  | cons x xs ih =>
    obtain ⟨i, hi⟩ := hxs x List.mem_cons_self
    rw [List.map_cons, List.prod_cons, symm_ι_mul G hi, hG x List.mem_cons_self,
      LinearMap.zero_apply, zero_add]
    refine ih (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)) fun y hy ↦ ?_
    obtain ⟨j, hj⟩ := hxs y (List.mem_cons_of_mem x hy)
    rw [LinearMap.comp_apply, sg_apply hj, map_units_smul]
    ext c
    change (i * j).negOnePow • G y (ι 𝓦.gr x * c) = 0
    rw [hG y (List.mem_cons_of_mem x hy), LinearMap.zero_apply, smul_zero]

/-- The differential of a linear cochain `α` of degree `n` on a word, if `Q` vanishes on the values
of `α` on the letters. By `PreLInfAlgebroid.Q_algebraMap` this is so if these values are constants,
as for the elements of a frame and of the dual frame. For words with `r + 1 ≥ 2` letters this is the
formula of the paper for the component `Q_r`. -/
theorem ceD_comp_letter_prod (n : ℤ) (α : W →ₗ[k] A) {xs : List W}
    (hxs : ∀ x ∈ xs, SetLike.IsHomogeneousElem 𝓦.gr x) (hα : ∀ x ∈ xs, s.Q (α x) = 0) :
    s.ceD n (α ∘ₗ letter 𝓦.gr) (xs.map (ι 𝓦.gr)).prod =
      -(n.negOnePow • α (s.q (xs.map (ι 𝓦.gr)).prod)) := by
  have h : ins (α ∘ₗ letter 𝓦.gr) s.Q (xs.map (ι 𝓦.gr)).prod = 0 :=
    (symm_eq_lift_comul (s.Q ∘ₗ α) _).symm.trans (symm_prod_eq_zero hxs hα)
  rw [ceD_apply, h, LinearMap.comp_apply, letter_coder, zero_sub]

/-! ### The square of the differential -/

/-- The square of the differential is, up to the sign, the composition with the square of the
coderivation. The other terms cancel, because `D` has square zero on functions. -/
theorem ceD_ceD_apply (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) (c : GSym 𝓦.gr) :
    s.ceD (n + 1) (s.ceD n φ) c = -φ (coder s.q (coder s.q c)) := by
  let Φ := sumComulRight ((s.Q ∘ₗ φ).compr₂ s.Q)
  have h₁ : sumComul c (s.Q ∘ₗ ins φ s.Q) = sumComul c Φ :=
    sumComul_assoc (fun u ↦ (sumComul_compr₂ u (s.Q ∘ₗ φ) s.Q).symm) c
  have h₂ : s.Q ∘ₗ s.ceD n φ = s.Q ∘ₗ ins φ s.Q - n.negOnePow • ((s.Q ∘ₗ φ) ∘ₗ coder s.q) :=
    LinearMap.ext fun u ↦ by
      change s.Q (ins φ s.Q u - n.negOnePow • φ (coder s.q u)) = _
      rw [map_sub, map_units_smul]
      rfl
  have h₃ : sumComul c (Φ + n.negOnePow •
      ((s.Q ∘ₗ φ) ∘ₗ sg (GSym.gr 𝓦.gr) 1).compl₂ (coder s.q)) = 0 := by
    rw [← map_zero (sumComul c)]
    refine sumComul_congr (fun r u hu v ↦ ?_) c
    change ins (s.Q (φ u)) s.Q v +
      n.negOnePow • s.Q (φ (sg (GSym.gr 𝓦.gr) 1 u)) (coder s.q v) = 0
    rw [← s.Q_Q (hφ r u hu) v, sg_apply hu, map_units_smul, map_units_smul, LinearMap.smul_apply,
      negOnePow_smul_smul, one_mul, add_comm r n]
  rw [map_add, sumComul_units_smul] at h₃
  rw [ceD_apply, ins_eq_sumComul, h₂, sumComul_sub, sumComul_units_smul, h₁, ceD_apply,
    ins_eq_sumComul, sumComul_coder s.isHomog_q, Int.negOnePow_succ, Units.neg_smul, smul_sub,
    smul_add, negOnePow_smul_smul, negOnePow_congr (a := n + n) (b := 0) (by
      rw [sub_zero]; exact ⟨n, rfl⟩), Int.negOnePow_zero, one_smul, eq_neg_of_add_eq_zero_left h₃]
  abel

end PreLInfAlgebroid

/-- **The Chevalley–Eilenberg differential of an `L∞`-algebroid has square zero.** -/
theorem LInfAlgebroid.ceD_ceD (s : LInfAlgebroid 𝓦) {n : ℤ} {φ : GSym 𝓦.gr →ₗ[k] A}
    (hφ : IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ) : s.ceD (n + 1) (s.ceD n φ) = 0 := by
  ext c
  rw [s.ceD_ceD_apply hφ, s.coder_coder, map_zero, neg_zero, LinearMap.zero_apply]

/-! ### The Jacobi identities follow from `D² = 0` -/

section Projective

variable [IsScalarTower k A W]

namespace DualBasis

variable (𝓑 : DualBasis 𝓦) (i : 𝓑.I)

/-- The coordinate with index `i`, with the sign for which it is linear in the graded sense. It is a
linear cochain of degree `-𝓑.deg i`. -/
noncomputable def gradedCoord : W →ₗ[k] A :=
  sg 𝓐.gr (𝓑.deg i) ∘ₗ FunLike.evalLinearMap k (𝓑.I →₀ A) i ∘ₗ 𝓑.coord.restrictScalars k

theorem gradedCoord_apply (x : W) : 𝓑.gradedCoord i x = sg 𝓐.gr (𝓑.deg i) (𝓑.coord x i) := rfl

theorem gradedCoord_smul {j : ℤ} {a : A} (ha : a ∈ 𝓐.gr j) (x : W) :
    𝓑.gradedCoord i (a • x) = (-𝓑.deg i * j).negOnePow • (a * 𝓑.gradedCoord i x) := by
  rw [gradedCoord_apply, gradedCoord_apply, map_smul, _root_.smul_apply, smul_eq_mul,
    sg_mul_of_mem ha]
  congr 1
  koszul_sign

theorem isHomog_gradedCoord : IsHomog 𝓦.gr 𝓐.gr (-𝓑.deg i) (𝓑.gradedCoord i) :=
  fun _ _ hx ↦ sg_mem (𝓑.coord_mem hx i) _

theorem isLin_gradedCoord_comp_letter :
    IsLin 𝓦 (-𝓑.deg i) (𝓑.gradedCoord i ∘ₗ letter 𝓦.gr) := by
  intro j a ha x c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, letter_ι_mul, letter_ι_mul,
    map_smul (𝓑.gradedCoord i) (counit 𝓦.gr c), map_smul (𝓑.gradedCoord i) (counit 𝓦.gr c),
    gradedCoord_smul 𝓑 i ha, smul_eq_mul, mul_smul_comm, smul_comm (counit 𝓦.gr c)]

/-- The coordinates separate the elements of `W`. -/
theorem eq_zero_of_gradedCoord {x : W} (h : ∀ i, 𝓑.gradedCoord i x = 0) : x = 0 := by
  have h' : 𝓑.coord x = 0 := Finsupp.ext fun i ↦ by
    have e := congrArg (sg 𝓐.gr (-𝓑.deg i)) (h i)
    rwa [gradedCoord_apply, sg_sg, neg_add_cancel, sg_zero, map_zero, LinearMap.id_apply] at e
  rw [← 𝓑.sum_coord x, h', map_zero]

end DualBasis

omit [Module A W] [IsScalarTower k A W] in
/-- A linear map on the letters which is homogeneous gives a homogeneous cochain. -/
private theorem isHomog_comp_letter {𝒲 : ℤ → Submodule k W} {n : ℤ} {α : W →ₗ[k] A}
    (hα : IsHomog 𝒲 𝓐.gr n α) : IsHomog (GSym.gr 𝒲) 𝓐.gr n (α ∘ₗ letter 𝒲) := by
  have h := hα.comp (isHomog_letter (𝒲 := 𝒲))
  rwa [zero_add] at h

/-- **The Jacobi identities follow from `D² = 0`** if `𝓦` is graded projective. It is enough to know
`D² = 0` for the linear cochains. -/
theorem PreLInfAlgebroid.jacobi_of_ceD_ceD (s : PreLInfAlgebroid 𝓦) (𝓑 : DualBasis 𝓦)
    (h : ∀ (n : ℤ) (α : W →ₗ[k] A), IsHomog 𝓦.gr 𝓐.gr n α → IsLin 𝓦 n (α ∘ₗ letter 𝓦.gr) →
      s.ceD (n + 1) (s.ceD n (α ∘ₗ letter 𝓦.gr)) = 0) (c : GSym 𝓦.gr) :
    s.q (coder s.q c) = 0 := by
  refine 𝓑.eq_zero_of_gradedCoord fun i ↦ ?_
  have hα := 𝓑.isHomog_gradedCoord i
  have e := LinearMap.congr_fun (h _ _ hα (𝓑.isLin_gradedCoord_comp_letter i)) c
  rwa [s.ceD_ceD_apply (isHomog_comp_letter hα), LinearMap.comp_apply, letter_coder,
    LinearMap.zero_apply, neg_eq_zero] at e

/-- **An `L∞`-algebroid is a structure for which the Chevalley–Eilenberg differential has square
zero** on the homogeneous multilinear cochains, if `𝓦` is graded projective. -/
theorem PreLInfAlgebroid.exists_lInfAlgebroid_iff (s : PreLInfAlgebroid 𝓦) (𝓑 : DualBasis 𝓦) :
    (∃ t : LInfAlgebroid 𝓦, t.toPreLInfAlgebroid = s) ↔
      ∀ (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ → IsLin 𝓦 n φ →
        s.ceD (n + 1) (s.ceD n φ) = 0 := by
  refine ⟨?_, fun h ↦ ⟨⟨s, s.jacobi_of_ceD_ceD 𝓑 fun n α hα hα' ↦
    h n _ (isHomog_comp_letter hα) hα'⟩, rfl⟩⟩
  rintro ⟨t, rfl⟩ n φ hφ _
  exact t.ceD_ceD hφ

/-- The Chevalley–Eilenberg differential determines the brackets and the anchors, if `𝓦` is graded
projective. -/
theorem PreLInfAlgebroid.eq_of_ceD_eq {s t : PreLInfAlgebroid 𝓦} (𝓑 : DualBasis 𝓦)
    (h : ∀ (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ → IsLin 𝓦 n φ →
      s.ceD n φ = t.ceD n φ) : s = t := by
  have hQ : s.Q = t.Q := hom_ext_of_mem (𝒲 := 𝓐.gr) fun i a ha ↦ by
    rw [← s.ceD_const i, ← t.ceD_const i]
    exact h i _ (isHomog_constCochain ha) (isLin_constCochain i a)
  have hq : s.q = t.q := LinearMap.ext fun c ↦ by
    refine sub_eq_zero.1 (𝓑.eq_zero_of_gradedCoord fun i ↦ ?_)
    have e := LinearMap.congr_fun (h _ _ (isHomog_comp_letter (𝓑.isHomog_gradedCoord i))
      (𝓑.isLin_gradedCoord_comp_letter i)) c
    rw [s.ceD_apply, t.ceD_apply, hQ, sub_right_inj, LinearMap.comp_apply, LinearMap.comp_apply,
      letter_coder, letter_coder] at e
    rw [map_sub, sub_eq_zero]
    exact smul_left_cancel _ e
  obtain ⟨q, Q⟩ := s
  obtain ⟨q', Q'⟩ := t
  obtain rfl : q = q' := hq
  obtain rfl : Q = Q' := hQ
  rfl

end Projective

/-! ### The pullback of cochains along an `L∞`-morphism -/

variable [Algebra ℚ k]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] {𝓜 : GrModule 𝓐 M}

section Taylor

variable {F : GSym 𝓦.gr →ₗ[k] M} (hF : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F) (hF1 : F 1 = 0)
include hF hF1

/-- Let `F` be a map of degree zero from the words of `𝓦` to `𝓜` which vanishes on the empty word.
The composition with the map of coalgebras which is given by the Taylor coefficients `F` commutes
with the products of cochains. -/
theorem cup_comp_expo (m : ℤ) (φ ψ : GSym 𝓜.gr →ₗ[k] A) :
    cup m (φ ∘ₗ expo (ℳ := 𝓜.gr) F) (ψ ∘ₗ expo (ℳ := 𝓜.gr) F) =
      cup m φ ψ ∘ₗ expo (ℳ := 𝓜.gr) F := by
  ext c
  rw [LinearMap.comp_apply, cup_eq_sumComul, cup_eq_sumComul,
    sumComul_of_comul_eq (comul_expo hF hF1 c)]
  refine sumComul_congr (fun r u _ v ↦ ?_) c
  change φ (expo (ℳ := 𝓜.gr) F (sg (GSym.gr 𝓦.gr) m u)) * ψ (expo (ℳ := 𝓜.gr) F v) =
    φ (sg (GSym.gr 𝓜.gr) m (expo (ℳ := 𝓜.gr) F u)) * ψ (expo (ℳ := 𝓜.gr) F v)
  rw [(isHomog_expo hF hF1).sg_apply, mul_zero, Int.negOnePow_zero, one_smul]

/-- Let `F` be a map of degree zero from the words of `𝓦` to `𝓜` which vanishes on the empty word.
The composition with the map of coalgebras which is given by the Taylor coefficients `F` preserves
the constant cochains. -/
theorem constCochain_comp_expo (a : A) :
    constCochain 𝓜.gr a ∘ₗ expo (ℳ := 𝓜.gr) F = constCochain 𝓦.gr a := by
  ext c
  rw [LinearMap.comp_apply, constCochain_apply, constCochain_apply, counit_expo hF hF1]

end Taylor

namespace LInfHom

variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} (F : LInfHom s t)

/-- The map of coalgebras of an `L∞`-morphism commutes with the coderivations. -/
theorem expo_coder (c : GSym 𝓦.gr) : expo F.F (coder s.q c) = coder t.q (expo F.F c) := by
  rw [GSym.expo_coder F.isHomog_F F.F_one s.isHomog_q s.q_one, coder_expo F.isHomog_F F.F_one]
  exact congrArg (ins · _ c) (LinearMap.ext fun c ↦ (F.map_q c).symm)

/-- **The pullback of cochains along an `L∞`-morphism commutes with the differentials.** -/
theorem ceD_comp_expo (n : ℤ) (φ : GSym 𝓜.gr →ₗ[k] A) :
    s.ceD n (φ ∘ₗ expo F.F) = t.ceD n φ ∘ₗ expo F.F := by
  ext c
  rw [LinearMap.comp_apply, s.ceD_apply, t.ceD_apply, LinearMap.comp_apply, F.expo_coder,
    ins_eq_sumComul, ins_eq_sumComul, sumComul_of_comul_eq (comul_expo F.isHomog_F F.F_one c)]
  exact congrArg (· - _) (sumComul_congr (fun r u _ v ↦ F.map_Q _ v) c)

/-- The pullback of cochains along an `L∞`-morphism commutes with the products. -/
theorem cup_comp_expo (m : ℤ) (φ ψ : GSym 𝓜.gr →ₗ[k] A) :
    cup m (φ ∘ₗ expo F.F) (ψ ∘ₗ expo F.F) = cup m φ ψ ∘ₗ expo F.F :=
  HolFol.cup_comp_expo F.isHomog_F F.F_one m φ ψ

/-- The pullback of a constant cochain along an `L∞`-morphism is the same constant. -/
theorem constCochain_comp_expo (a : A) :
    constCochain 𝓜.gr a ∘ₗ expo F.F = constCochain 𝓦.gr a :=
  HolFol.constCochain_comp_expo F.isHomog_F F.F_one a

/-- The pullback of cochains along an `L∞`-morphism preserves the degree. -/
theorem isHomog_comp_expo {n : ℤ} {φ : GSym 𝓜.gr →ₗ[k] A}
    (hφ : IsHomog (GSym.gr 𝓜.gr) 𝓐.gr n φ) :
    IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n (φ ∘ₗ expo F.F) := by
  have h := hφ.comp (isHomog_expo F.isHomog_F F.F_one)
  rwa [zero_add] at h

/-- The pullback of a multilinear cochain along an `L∞`-morphism is multilinear. -/
theorem isLin_comp_expo {n : ℤ} {φ : GSym 𝓜.gr →ₗ[k] A} (hφ : IsLin 𝓜 n φ) :
    IsLin 𝓦 n (φ ∘ₗ expo F.F) := by
  intro i a ha x c
  have h (y : W) : φ (expo F.F (ι 𝓦.gr y * c)) =
      sumComul c ((GSym.curry φ ∘ₗ GSym.curry F.F y).compl₂ (expo F.F)) := by
    rw [expo_ι_mul F.isHomog_F F.F_one]
    exact (sumComul_compr₂ c _ φ).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, h, smul_eq_mul,
    ← LinearMap.mulLeft_apply k a, ← sumComul_compr₂, ← sumComul_units_smul]
  refine sumComul_congr (fun r u _ v ↦ ?_) c
  change φ (ι 𝓜.gr (F.F (ι 𝓦.gr (a • x) * u)) * expo F.F v) =
    (n * i).negOnePow • (a * φ (ι 𝓜.gr (F.F (ι 𝓦.gr x * u)) * expo F.F v))
  rw [F.isLin_F ha, zero_mul, Int.negOnePow_zero, one_smul, hφ ha, smul_eq_mul]

end LInfHom

end HolFol
