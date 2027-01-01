module

public import GlobalResolutions.CohesiveInternal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cohesive modules over a cylinder

Let `𝓒` be a cylinder on a commutative dg algebra `𝓑` with the functions `f : A → B`
(`HolFol.Cdga.Cylinder`). We think of the elements of `𝓒` as families of elements of `𝓑` over the
interval: `ev i : 𝓒 → 𝓑` is the value at the end point `i`, `const : 𝓑 → 𝓒` sends an element to the
constant family, `h i : C → C` is the integration from the end point `i`, and `F^r ⊆ C` is the
filtration by the degree of the values. The elements of `A` are constant families of functions. A
family of functions over the interval need not be constant, so `𝓒` is not connected in general.

For graded finitely generated projective `A`-modules `V` and `W` we define:

* `Cdga.Cylinder.tensorFil`: the part `V ⊗ F^r` of `V ⊗_A C`;
* `Cdga.Cylinder.homFil`: the filtration `F^r Hom` of the right linear maps
  `θ : V ⊗_A C → W ⊗_A C` of degree `m` by the condition `θ (x ⊗ 1) ∈ W ⊗ F^r` for all `x ∈ V`. It
  has finite length, because `V` and `W` are bounded and the elements of `F^r` have at least the
  degree `r` (`Cdga.Cylinder.exists_homFil_eq_bot`);
* `Cdga.Cylinder.tensorContr`: the operator `h̃ (y ⊗ c) = (-1) ^ |y| y ⊗ h i c` on `V ⊗_A C`;
* `Cdga.Cylinder.homContr`: for a right linear map `θ` of degree `m` the right linear map `K θ` of
  degree `m - 1` with `(K θ) (x ⊗ 1) = h̃ (θ (x ⊗ 1))`.

A cohesive module `P = (V, D)` over `𝓒` is pointed with the internal differential `δ`, an `A`-linear
map `V → V` of degree one, if `D (x ⊗ 1) - δ x ⊗ 1` belongs to `V ⊗ F^1` for all `x`
(`CohesiveModule.IsPointed`). If `H : 𝓑₁ → 𝓒` is a pointed homomorphism on a connected dg algebra,
then the extension of scalars `H_* E` of each cohesive module `E` is pointed with the internal
differential of `E` (`CohesiveModule.isPointed_map`).

The main result is the formula `CohesiveModule.IsPointed.homContr_homotopy`: for pointed modules the
operator `K` is a contraction of the Hom complex to the constant families, up to terms in the next
part of the filtration:

  `d (K θ) + K (d θ) - θ + const_* (ev i)_* θ ∈ F^(r+1) Hom` for `θ ∈ F^r Hom`.
-/

@[expose] public section

noncomputable section

open HolFol GlobalResolutions GlobalResolutions.Kernel.Balanced GlobalResolutions.GradedProjective

universe u v v₁ v₂ v₃ w

variable {A : Type u} [CommRing A] [Algebra ℝ A] {B : Type v₁} [Ring B] [Algebra ℝ B]
  {C : Type v₂} [Ring C] [Algebra ℝ C] {B₁ : Type v₃} [Ring B₁] [Algebra ℝ B₁] {𝓑 : Cdga ℝ B}
  {𝓒 : Cdga ℝ C} {𝓑₁ : Cdga ℝ B₁} {f : 𝓑.Functions A} {f₁ : 𝓑₁.Functions A}

namespace HolFol.Cdga.Cylinder

variable (Z : Cdga.Cylinder f 𝓒)

/-! ### Homomorphisms -/

/-- If the homomorphism `φ` to `𝓑` is the identity on functions, then the constant families
`const ∘ φ` are a pointed homomorphism to the cylinder. -/
theorem isPointed_const_comp {φ : CdgaHom 𝓑₁ 𝓑} (hφ : φ.IsOver f₁ f) :
    Z.IsPointed f₁ (Z.const.comp φ) where
  isOver := Z.const_isOver.comp hφ
  map_mem_fil n hn _ hb := Z.const_mem_fil n hn _ (φ.map_mem hb)

/-- The values of the elements of `F^1` at the end points are sums of elements of positive
degree. -/
theorem ev_mem_positive (i : Fin 2) {c : C} (hc : c ∈ Z.fil 1) :
    (Z.ev i).toAlgHom c ∈ 𝓑.positive := by
  classical
  rw [← DirectSum.sum_support_decompose 𝓒.gr c, map_sum]
  refine sum_mem fun n _ => ?_
  have hn := (DirectSum.decompose 𝓒.gr c n).2
  rcases lt_or_ge 0 n with h | h
  · exact Cdga.mem_positive h ((Z.ev i).map_mem hn)
  · rw [Z.eq_zero_of_mem_fil 1 n (by rw [Nat.cast_one]; omega) _ (Z.decompose_mem_fil 1 c hc n) hn,
      map_zero]
    exact zero_mem _

/-! ### The filtration -/

/-- The part `V ⊗ F^r` of the filtration of `V ⊗_A C`: the span of the elements `x ⊗ c`
with `c ∈ F^r`. -/
abbrev tensorFil (V : GradedProjective.{u, w} A) (r : ℕ) : Submodule ℝ (V.Tensor Z.functions) :=
  V.tensorSpan Z.functions (Z.fil r)

section Filtration

variable {V W X : GradedProjective.{u, w} A} {m n p : ℤ} {r s : ℕ}

variable (V) in
theorem tensorFil_zero : Z.tensorFil V 0 = ⊤ := by
  rw [tensorFil, Z.fil_zero, tensorSpan_top]

theorem tensorFil_anti (h : r ≤ s) : Z.tensorFil V s ≤ Z.tensorFil V r :=
  tensorSpan_mono (Z.fil_anti h)

/-- The filtration is multiplicative. -/
theorem act_mem_tensorFil {z : V.Tensor Z.functions} (hz : z ∈ Z.tensorFil V r) {c : C}
    (hc : c ∈ Z.fil s) : (V.tensor Z.functions).act z c ∈ Z.tensorFil V (r + s) :=
  act_mem_tensorSpan (fun _ hb => Z.mul_mem_fil hb hc) hz

variable (V W) in
/-- The part `F^r Hom` of the filtration of the right linear maps `V ⊗_A C → W ⊗_A C` of
degree `m`: the maps `θ` with `θ (x ⊗ 1) ∈ W ⊗ F^r` for all `x ∈ V`. -/
def homFil (m : ℤ) (r : ℕ) : Submodule ℝ (V.Hom W Z.functions m) where
  carrier := {θ | ∀ x, θ.1 (V.tmul Z.functions x 1) ∈ Z.tensorFil W r}
  add_mem' hθ hθ' x := add_mem (hθ x) (hθ' x)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hθ x := Submodule.smul_mem _ c (hθ x)

variable {Z} in
theorem mem_homFil_iff {θ : V.Hom W Z.functions m} :
    θ ∈ Z.homFil V W m r ↔ ∀ x, θ.1 (V.tmul Z.functions x 1) ∈ Z.tensorFil W r := Iff.rfl

variable (V W m) in
theorem homFil_zero : Z.homFil V W m 0 = ⊤ :=
  Submodule.eq_top_iff'.2 fun θ x => by rw [tensorFil_zero]; trivial

theorem homFil_anti (h : r ≤ s) : Z.homFil V W m s ≤ Z.homFil V W m r :=
  fun _ hθ x => Z.tensorFil_anti h (hθ x)

variable {Z} in
/-- The maps in `F^r Hom` send `V ⊗ F^s` to `W ⊗ F^(r+s)`. -/
theorem apply_mem_tensorFil {θ : V.Hom W Z.functions m} (hθ : θ ∈ Z.homFil V W m r)
    {z : V.Tensor Z.functions} (hz : z ∈ Z.tensorFil V s) : θ.1 z ∈ Z.tensorFil W (r + s) := by
  have h : Z.tensorFil V s ≤ (Z.tensorFil W (r + s)).comap θ.1 := tensorSpan_le.2 fun x c hc => by
    rw [Submodule.mem_comap, Hom.apply_tmul]
    exact Z.act_mem_tensorFil (hθ x) hc
  exact h hz

variable {Z} in
/-- The filtration of the right linear maps is compatible with the composition. -/
theorem comp_mem_homFil {G : W.Hom X Z.functions n} (hG : G ∈ Z.homFil W X n r)
    {F : V.Hom W Z.functions m} (hF : F ∈ Z.homFil V W m s) (h : n + m = p) :
    Hom.comp G F h ∈ Z.homFil V X p (r + s) := fun x => apply_mem_tensorFil hG (hF x)

variable (V W m) in
/-- The filtration of the right linear maps of degree `m` has finite length. Indeed the degrees
of `V` are at most `b` and the degrees of `W` are at least `a` for some integers `a` and `b`. If `x`
has the degree `i`, then `θ (x ⊗ 1)` is a sum of elements `y ⊗ c`, where `c ∈ F^r` is homogeneous
of degree `i + m - |y| ≤ b + m - a`. Such elements `c` are zero if `b + m - a < r`. -/
theorem exists_homFil_eq_bot : ∃ r, Z.homFil V W m r = ⊥ := by
  obtain ⟨-, b, -, -, hV⟩ := V.exists_bounds
  obtain ⟨a, -, -, hW, -⟩ := W.exists_bounds
  obtain ⟨r, hr⟩ : ∃ r : ℕ, b + m - a < r := ⟨(b + m - a + 1).toNat, by omega⟩
  refine ⟨r, (Submodule.eq_bot_iff _).2 fun θ hθ => Hom.ext_tmul_one fun x => ?_⟩
  change θ.1 (V.tmul Z.functions x 1) = 0
  induction x using V.grade.induction with
  | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, hu, hv, add_zero]
  | hom i x hx =>
    rcases lt_or_ge b i with hi | hi
    · rw [hV i hi, Submodule.mem_bot] at hx
      rw [hx, map_zero, LinearMap.zero_apply, map_zero]
    · have h := mem_span_of_mem_tensorSpan (Z.decompose_mem_fil r) (hθ x)
        (Hom.apply_mem θ (tmul_one_mem Z.functions hx))
      rw [← Submodule.mem_bot ℝ]
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨j, k, y, c, hy, hc, hc', hjk, rfl⟩
      rcases lt_or_ge j a with hj | hj
      · rw [hW j hj, Submodule.mem_bot] at hy
        rw [hy, map_zero]
        exact zero_mem _
      · rw [Z.eq_zero_of_mem_fil r k (by omega) c hc' hc, map_zero]
        exact zero_mem _

end Filtration

/-! ### The contraction -/

section Contraction

variable (V : GradedProjective.{u, w} A) (i : Fin 2)

/-- The operator `h̃ (y ⊗ c) = (-1) ^ |y| y ⊗ h i c` on `V ⊗_A C`, where `h i` is the integration
from the end point `i` of the cylinder. -/
def tensorContr : V.Tensor Z.functions →ₗ[ℝ] V.Tensor Z.functions :=
  lift V.right Z.functions.scalarMap
    (((V.tmul Z.functions).comp V.grade.parity).compl₂ (Z.contr i)) fun x a c => by
      change V.tmul Z.functions (V.grade.parity (a • x)) (Z.contr i c) =
        V.tmul Z.functions (V.grade.parity x) (Z.contr i (Z.functions.toAlgHom a * c))
      rw [parity_smul, smul_tmul, Z.contr_functions_mul]

variable {V} in
theorem tensorContr_tmul {j : ℤ} {y : V} (hy : y ∈ V.grade.part j) (c : C) :
    Z.tensorContr V i (V.tmul Z.functions y c) =
      koszul j • V.tmul Z.functions y (Z.contr i c) := by
  change V.tmul Z.functions (V.grade.parity y) (Z.contr i c) = _
  rw [V.grade.parity_of_mem hy, map_zsmul, LinearMap.smul_apply]

/-- The operator `h̃` has degree `-1`. -/
theorem tensorContr_mem {n : ℤ} {z : V.Tensor Z.functions}
    (hz : z ∈ (V.tensor Z.functions).grade.part n) :
    Z.tensorContr V i z ∈ (V.tensor Z.functions).grade.part (n - 1) := by
  refine grade_induction V.right Z.functions.scalarMap hz (fun j k y c hy hc h => ?_)
    fun u v hu hv => ?_
  · change Z.tensorContr V i (V.tmul Z.functions y c) ∈ _
    rw [Z.tensorContr_tmul i hy, show n - 1 = j + (k - 1) by omega]
    exact zsmul_mem (tmul_mem Z.functions hy (Z.contr_mem i hc)) _
  · rw [map_add]
    exact add_mem hu hv

/-- The operator `h̃` commutes with the right action of the functions. -/
theorem tensorContr_act (z : V.Tensor Z.functions) (a : A) :
    Z.tensorContr V i ((V.tensor Z.functions).act z (Z.functions.toAlgHom a)) =
      (V.tensor Z.functions).act (Z.tensorContr V i z) (Z.functions.toAlgHom a) := by
  induction z using tensor_induction with
  | tmul j k y c hy _ =>
    rw [act_tmul, Z.tensorContr_tmul i hy, Z.tensorContr_tmul i hy, map_zsmul,
      LinearMap.smul_apply, act_tmul, ← Z.functions.mul_comm, Z.contr_functions_mul,
      Z.functions.mul_comm]
  | add u v hu hv =>
    rw [map_add, LinearMap.add_apply, map_add, hu, hv, map_add, map_add, LinearMap.add_apply]

variable {V} in
/-- The operator `h̃` preserves the filtration. -/
theorem tensorContr_mem_tensorFil {r : ℕ} {z : V.Tensor Z.functions} (hz : z ∈ Z.tensorFil V r) :
    Z.tensorContr V i z ∈ Z.tensorFil V r := by
  have h : Z.tensorFil V r ≤ (Z.tensorFil V r).comap (Z.tensorContr V i) :=
    tensorSpan_le.2 fun y c hc =>
      tmul_mem_tensorSpan (V.grade.parity y) (Z.contr_mem_fil i r c hc)
  exact h hz

/-- The values of `h̃` vanish at the end point `i`. -/
theorem push_tensorContr (z : V.Tensor Z.functions) :
    V.push (Z.ev i) (Z.ev_isOver i) (Z.tensorContr V i z) = 0 := by
  induction z using tensor_induction with
  | tmul j k y c hy _ =>
    rw [Z.tensorContr_tmul i hy, map_zsmul, push_tmul, Z.ev_contr, map_zero, smul_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

variable {V} {W : GradedProjective.{u, w} A} {m n : ℤ} (h : m + 1 = n)

/-- For a right linear map `θ` of degree `n` the right linear map `K θ` of degree `m = n - 1` with
`(K θ) (x ⊗ 1) = h̃ (θ (x ⊗ 1))` for all `x`. -/
def homContr (θ : V.Hom W Z.functions n) : V.Hom W Z.functions m :=
  Hom.ofValues ((Z.tensorContr W i).comp (θ.1.comp ((V.tmul Z.functions).flip 1)))
    (fun j x hx => by
      have h' := Z.tensorContr_mem W i (Hom.apply_mem θ (tmul_one_mem Z.functions hx))
      rwa [show j + n - 1 = j + m by omega] at h')
    (fun a x => by
      change Z.tensorContr W i (θ.1 (V.tmul Z.functions (a • x) 1)) = _
      rw [Hom.apply_smul_tmul_one, tensorContr_act]
      rfl)

theorem homContr_tmul_one (θ : V.Hom W Z.functions n) (x : V) :
    (Z.homContr i h θ).1 (V.tmul Z.functions x 1) =
      Z.tensorContr W i (θ.1 (V.tmul Z.functions x 1)) :=
  Hom.ofValues_tmul_one _ _ _ x

/-- The operator `K` preserves the filtration. -/
theorem homContr_mem_homFil {r : ℕ} {θ : V.Hom W Z.functions n} (hθ : θ ∈ Z.homFil V W n r) :
    Z.homContr i h θ ∈ Z.homFil V W m r := fun x => by
  rw [homContr_tmul_one]
  exact Z.tensorContr_mem_tensorFil i (hθ x)

/-- The map `K θ` vanishes at the end point `i`. -/
theorem map_homContr (θ : V.Hom W Z.functions n) :
    Hom.map (Z.ev i) (Z.ev_isOver i) (Z.homContr i h θ) = 0 :=
  Hom.ext_tmul_one fun x => by
    rw [Hom.map_tmul_one, homContr_tmul_one, push_tensorContr]
    rfl

end Contraction

end HolFol.Cdga.Cylinder

namespace GlobalResolutions.CohesiveModule

open HolFol.Cdga.Cylinder

/-! ### Pointed modules -/

/-- A cohesive module `P = (V, D)` over the cylinder `𝓒` is pointed with the internal differential
`δ : V → V` if `δ` is an `A`-linear map of degree one and `D (x ⊗ 1) - δ x ⊗ 1` belongs to `V ⊗ F^1`
for all `x`. -/
structure IsPointed (Z : Cdga.Cylinder f 𝓒) (P : CohesiveModule.{u, v₂, w} Z.functions)
    (δ : P.carrier →ₗ[A] P.carrier) : Prop where
  /-- The map `δ` has degree one. -/
  map_mem : ∀ {i : ℤ} {x : P.carrier}, x ∈ P.grade.part i → δ x ∈ P.grade.part (i + 1)
  /-- The superconnection agrees with `δ` modulo `V ⊗ F^1`. -/
  D_sub_mem : ∀ x : P.carrier, P.D (P.tmul Z.functions x 1) - P.tmul Z.functions (δ x) 1 ∈
    Z.tensorFil P.toGradedProjective 1

/-- Let `H` be a pointed homomorphism from a connected dg algebra `𝓑₁` to the cylinder. Then the
extension of scalars `H_* E` of each cohesive module `E` over `𝓑₁` is pointed with the internal
differential of `E`. -/
theorem isPointed_map (hf₁ : f₁.IsConnected) {Z : Cdga.Cylinder f 𝓒} {H : CdgaHom 𝓑₁ 𝓒}
    (hH : Z.IsPointed f₁ H) (E : CohesiveModule.{u, v₃, w} f₁) :
    (E.map H hH.isOver).IsPointed Z (E.internal hf₁) where
  map_mem hx := E.internal_mem hf₁ hx
  D_sub_mem x := by
    have hH' : 𝓑₁.positive ≤ (Z.fil 1).comap H.toAlgHom.toLinearMap :=
      Cdga.positive_le.2 hH.map_mem_fil
    have h := push_mem_tensorSpan (V := E.toGradedProjective) hH.isOver (S := 𝓑₁.positive)
      (S' := Z.fil 1) (fun b hb => hH' hb) (E.D_sub_internal_mem hf₁ x)
    rwa [map_sub, push_tmul_one, ← map_D_tmul_one] at h

namespace IsPointed

variable {Z : Cdga.Cylinder f 𝓒} {P P' : CohesiveModule.{u, v₂, w} Z.functions}
  {δ : P.carrier →ₗ[A] P.carrier} {δ' : P'.carrier →ₗ[A] P'.carrier}

/-- For a pointed module `P = (V, D)` the operator `h̃` is a contraction of `V ⊗_A C` to the
constant families, up to terms in the next part of the filtration: for `z ∈ V ⊗ F^r` the element
`D (h̃ z) + h̃ (D z) - z + const (ev i z)` belongs to `V ⊗ F^(r+1)`. -/
theorem tensorContr_homotopy (hP : P.IsPointed Z δ) (i : Fin 2) {r : ℕ} {z : P.Tensor Z.functions}
    (hz : z ∈ Z.tensorFil P.toGradedProjective r) :
    P.D (Z.tensorContr P.toGradedProjective i z) + Z.tensorContr P.toGradedProjective i (P.D z) -
      z + P.push Z.const Z.const_isOver (P.push (Z.ev i) (Z.ev_isOver i) z) ∈
        Z.tensorFil P.toGradedProjective (r + 1) := by
  have h : Z.tensorFil P.toGradedProjective r ≤ (Z.tensorFil P.toGradedProjective (r + 1)).comap
      (P.D ∘ₗ Z.tensorContr P.toGradedProjective i + Z.tensorContr P.toGradedProjective i ∘ₗ P.D -
        LinearMap.id + P.push Z.const Z.const_isOver ∘ₗ P.push (Z.ev i) (Z.ev_isOver i)) := by
    refine tensorSpan_le.2 fun y c hc => ?_
    induction y using P.grade.induction with
    | add u v hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
    | hom j y hy =>
      change P.D (Z.tensorContr P.toGradedProjective i (P.tmul Z.functions y c)) +
        Z.tensorContr P.toGradedProjective i (P.D (P.tmul Z.functions y c)) -
        P.tmul Z.functions y c +
        P.tmul Z.functions y (Z.const.toAlgHom ((Z.ev i).toAlgHom c)) ∈
          Z.tensorFil P.toGradedProjective (r + 1)
      obtain ⟨w, hw⟩ : ∃ w, w = P.D (P.tmul Z.functions y 1) - P.tmul Z.functions (δ y) 1 :=
        ⟨_, rfl⟩
      have hw' : w ∈ Z.tensorFil P.toGradedProjective 1 := hw ▸ hP.D_sub_mem y
      have hD : P.D (P.tmul Z.functions y 1) = P.tmul Z.functions (δ y) 1 + w := by
        rw [hw, add_sub_cancel]
      rw [Z.tensorContr_tmul i hy, map_zsmul, P.D_tmul hy (Z.contr i c), P.D_tmul hy c, hD,
        map_add, LinearMap.add_apply, LinearMap.add_apply, act_tmul, act_tmul, one_mul, one_mul,
        map_add, map_add, map_zsmul, Z.tensorContr_tmul i hy, Z.tensorContr_tmul i (hP.map_mem hy)]
      have e1 := Z.act_mem_tensorFil hw' (Z.contr_mem_fil i r c hc)
      have e2 := Z.tensorContr_mem_tensorFil i (Z.act_mem_tensorFil hw' hc)
      have e3 := congrArg (P.tmul Z.functions y) (Z.d_contr_add i c)
      rw [map_add, map_sub] at e3
      have e4 := add_mem (zsmul_mem e1 (koszul j)) e2
      rw [add_comm 1 r] at e4
      convert e4 using 1
      rw [koszul_add_one, smul_add, smul_add, smul_smul, smul_smul, koszul_sq, one_smul, one_smul,
        neg_smul]
      linear_combination (norm := module) e3
  exact h hz

/-- For pointed modules the operator `K` is a contraction of the Hom complex to the constant
families, up to terms in the next part of the filtration: for `θ ∈ F^r Hom` the morphism
`d (K θ) + K (d θ) - θ + const_* (ev i)_* θ` belongs to `F^(r+1) Hom`. -/
theorem homContr_homotopy (hP : P.IsPointed Z δ) (hP' : P'.IsPointed Z δ') (i : Fin 2)
    {l m n : ℤ} (h : l + 1 = m) (h' : m + 1 = n) {r : ℕ} {θ : P.Hom P' m}
    (hθ : θ ∈ Z.homFil P.toGradedProjective P'.toGradedProjective m r) :
    P.dHom P' h (Z.homContr i h θ) + Z.homContr i h' (P.dHom P' h' θ) - θ +
      Hom.map Z.const Z.const_isOver (Hom.map (Z.ev i) (Z.ev_isOver i) θ) ∈
        Z.homFil P.toGradedProjective P'.toGradedProjective m (r + 1) := fun x => by
  obtain ⟨w, hw⟩ : ∃ w, w = P.D (P.tmul Z.functions x 1) - P.tmul Z.functions (δ x) 1 := ⟨_, rfl⟩
  have hw' : w ∈ Z.tensorFil P.toGradedProjective 1 := hw ▸ hP.D_sub_mem x
  have hD : P.D (P.tmul Z.functions x 1) = P.tmul Z.functions (δ x) 1 + w := by
    rw [hw, add_sub_cancel]
  have e1 := hP'.tensorContr_homotopy i (hθ x)
  have e2 : (Z.homContr i h θ).1 (P.D (P.tmul Z.functions x 1)) -
      Z.tensorContr P'.toGradedProjective i (θ.1 (P.D (P.tmul Z.functions x 1))) ∈
        Z.tensorFil P'.toGradedProjective (r + 1) := by
    rw [hD, map_add, map_add, map_add, homContr_tmul_one, add_sub_add_left_eq_sub]
    exact sub_mem (apply_mem_tensorFil (Z.homContr_mem_homFil i h hθ) hw')
      (Z.tensorContr_mem_tensorFil i (apply_mem_tensorFil hθ hw'))
  have e3 := sub_mem e1 (zsmul_mem e2 (koszul l))
  convert e3 using 1
  change P'.D ((Z.homContr i h θ).1 (P.tmul Z.functions x 1)) -
      koszul l • (Z.homContr i h θ).1 (P.D (P.tmul Z.functions x 1)) +
      (Z.homContr i h' (P.dHom P' h' θ)).1 (P.tmul Z.functions x 1) -
      θ.1 (P.tmul Z.functions x 1) +
      (Hom.map Z.const Z.const_isOver (Hom.map (Z.ev i) (Z.ev_isOver i) θ)).1
        (P.tmul Z.functions x 1) = _
  have hk : koszul m = -koszul l := by rw [← h, koszul_add_one]
  rw [homContr_tmul_one, homContr_tmul_one, dHom_apply, Hom.map_tmul_one, Hom.map_tmul_one,
    map_sub, map_zsmul, hk, neg_smul, smul_sub]
  abel

end IsPointed

end GlobalResolutions.CohesiveModule
