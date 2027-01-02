module

public import Resolution.Higher.Lifting
public import Resolution.Higher.LinearFields
public import Resolution.Higher.Projection

/-!
# The Euler operators of the weights and the total Euler field

Let a graded module have weights, which are a second grading by integers. The Euler operator of the
weights multiplies an element of weight `d` by `d` (`eulerOperator`). It extends to a derivation
`θ` of the words in the elements of the module, which multiplies the words of total weight `D` by
`D` (`der_eulerOperator`). If the ground ring contains `ℚ`, then the weights are the eigenvalues:

* an operation `f` has the weight `v` if and only if `θ ∘ f - f ∘ θ = v f`
  (`hasWeight_iff_eulerOperator`);
* in terms of coderivations, this means that the commutator of `θ` with the coderivation of `f` is
  `v` times the coderivation of `f` (`hasWeight_iff_commutator_coder`).

The functions on a graded bundle are the multilinear cochains, linear maps from the words in the
sections to the algebra `A` of the functions on the base. The formulas below are defined for all
linear maps. If `A` has weights with the Euler operator `E`, then the total Euler field of Section 8
of the paper is the linear vector field on the graded bundle that is given by `E` and `θ`, the
operator `Ẽ φ = E ∘ φ - φ ∘ θ` on the functions `φ` (`totalEulerField`).

* `Ẽ` is a derivation of degree zero of the algebra of functions (`totalEulerField_cup`), and it
  preserves the multilinear functions (`isLin_totalEulerField`).
* `commute_totalEulerField_ceD_iff`: if the module is graded projective and the ground ring contains
  `ℚ`, then the field `Ẽ` commutes with the homological vector field of a structure, its
  Chevalley–Eilenberg differential, if and only if all brackets and all anchors have weight zero.
* `hasWeight_zero_iff_totalEulerField_comp_expo`: if the target is graded projective and the ground
  ring contains `ℚ`, then the Taylor coefficients of an `L∞`-morphism have weight zero if and only
  if the pullback of functions intertwines the two total Euler fields.

For complexes of free modules over a polynomial ring the formula of the paper in coordinates is
proved in `Resolution/Higher/EulerField.lean`.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TensorProduct

namespace Resolution

/-! ### The Euler operator of a grading -/

section Operator

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰]

variable (𝒰) in
/-- The Euler operator of a grading by integers, the weights: it multiplies an element of weight `d`
by `d`. -/
def eulerOperator : W →ₗ[k] W :=
  DirectSum.toModule k ℤ W (fun d ↦ d • (𝒰 d).subtype) ∘ₗ (decomposeLinearEquiv 𝒰).toLinearMap

theorem eulerOperator_of_mem {d : ℤ} {x : W} (hx : x ∈ 𝒰 d) : eulerOperator 𝒰 x = d • x := by
  rw [eulerOperator, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem _ hx, ← lof_eq_of k, toModule_lof]
  rfl

/-- The Euler operator multiplies the component of weight `d` by `d`. -/
theorem decompose_eulerOperator (x : W) (d : ℤ) :
    (decompose 𝒰 (eulerOperator 𝒰 x) d : W) = d • (decompose 𝒰 x d : W) := by
  induction x using Decomposition.inductionOn 𝒰 with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy, smul_add]
  | @homogeneous e x =>
    have hx : e • (x : W) ∈ 𝒰 e := zsmul_mem x.2 e
    rw [eulerOperator_of_mem x.2]
    obtain rfl | h := eq_or_ne e d
    · rw [decompose_of_mem_same _ hx, decompose_of_mem_same _ x.2]
    · rw [decompose_of_mem_ne _ hx h, decompose_of_mem_ne _ x.2 h, smul_zero]

/-- A module over a ring that contains `ℚ` has no torsion. -/
private theorem eulerField_eq_zero_of_zsmul [Algebra ℚ k] {n : ℤ} (hn : n ≠ 0) {x : W}
    (h : n • x = 0) : x = 0 := by
  have e : algebraMap ℚ k (n : ℚ)⁻¹ * (n : k) = 1 := by
    rw [← map_intCast (algebraMap ℚ k), ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), map_one]
  rw [← one_smul k x, ← e, mul_smul, Int.cast_smul_eq_zsmul, h, smul_zero]

/-- Let the ground ring contain `ℚ`. Then the elements of weight `d` are the eigenvectors of the
Euler operator for the eigenvalue `d`. -/
theorem mem_iff_eulerOperator_eq [Algebra ℚ k] {d : ℤ} {x : W} :
    x ∈ 𝒰 d ↔ eulerOperator 𝒰 x = d • x := by
  classical
  refine ⟨eulerOperator_of_mem, fun h ↦ ?_⟩
  have zero (e : ℤ) (he : e ≠ d) : (decompose 𝒰 x e : W) = 0 := by
    refine eulerField_eq_zero_of_zsmul (k := k) (sub_ne_zero.2 he) ?_
    rw [sub_smul, ← decompose_eulerOperator, h, sub_eq_zero]
    exact congrArg Subtype.val (congrArg (· e) (map_zsmul (decomposeAddEquiv 𝒰) d x))
  have sum := sum_support_decompose 𝒰 x
  rw [Finset.sum_eq_single d (fun e _ ↦ zero e) fun h ↦ by simpa using h] at sum
  exact sum ▸ (decompose 𝒰 x d).2

end Operator

/-! ### The Euler operator on words -/

section Words

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒲] [Decomposition 𝒰]
  {N : Type*} [AddCommGroup N] [Module k N] {𝒩 : ℤ → Submodule k N} [Decomposition 𝒩]

omit [Decomposition 𝒲] in
/-- The Euler operator of the weights preserves the degrees. -/
theorem isHomog_eulerOperator (h : Compatible 𝒲 𝒰) : IsHomog 𝒲 𝒲 0 (eulerOperator 𝒰) :=
  fun i x hx ↦ by
    rw [add_zero]
    induction hx using h.induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | homogeneous d x hx hx' => rw [eulerOperator_of_mem hx']; exact zsmul_mem hx d

/-- The Euler operator of the letters extends to a derivation of `GSym 𝒲`. It multiplies the words
of total weight `D` by `D`. -/
theorem der_eulerOperator (h : Compatible 𝒲 𝒰) {D : ℤ} {c : GSym 𝒲}
    (hc : c ∈ wordWeight 𝒲 𝒰 D) : der (eulerOperator 𝒰) c = D • c :=
  der_apply_of_mem_wordWeight (isHomog_eulerOperator h) (fun _ _ ↦ eulerOperator_of_mem) hc

/-- **The weight as an eigenvalue.** Let the ground ring contain `ℚ`. An operation `f` has the
weight `v` if and only if `θ ∘ f - f ∘ θ = v f`, where `θ` stands for the Euler operators on the
values and on the words. -/
theorem hasWeight_iff_eulerOperator [Algebra ℚ k] (h : Compatible 𝒲 𝒰) {v : ℤ}
    {f : GSym 𝒲 →ₗ[k] N} : HasWeight 𝒲 𝒰 𝒩 v f ↔
      eulerOperator 𝒩 ∘ₗ f - f ∘ₗ der (eulerOperator 𝒰) = v • f :=
  ⟨fun hf ↦ hom_ext_wordWeight h fun _ _ hc ↦ hf.comp_sub_comp_der_apply (isHomog_eulerOperator h)
      (fun _ _ ↦ eulerOperator_of_mem) (fun _ _ ↦ eulerOperator_of_mem) hc,
    fun e ↦ .of_comp_sub_comp_der e (isHomog_eulerOperator h) (fun _ _ ↦ eulerOperator_of_mem)
      fun _ _ ↦ mem_iff_eulerOperator_eq.2⟩

/-- **The commutator with the Euler operator of the words.** Let the ground ring contain `ℚ`. An
operation has the weight `v` if and only if the commutator of the coderivation of the Euler operator
with the coderivation of the operation is `v` times the coderivation of the operation. -/
theorem hasWeight_iff_commutator_coder [Algebra ℚ k] (h : Compatible 𝒲 𝒰) {m v : ℤ}
    {f : GSym 𝒲 →ₗ[k] W} (hf : IsHomog (gr 𝒲) 𝒲 m f) : HasWeight 𝒲 𝒰 𝒰 v f ↔
      der (eulerOperator 𝒰) ∘ₗ GSym.coder f - GSym.coder f ∘ₗ der (eulerOperator 𝒰) =
        v • GSym.coder f :=
  (hasWeight_iff_eulerOperator h).trans
    (der_comp_coder_sub_eq_smul_iff (isHomog_eulerOperator h) hf).symm

/-- **Commutators add weights.** The commutator of the coderivations of two operations of the
weights `e` and `e'` is the coderivation of an operation of weight `e + e'`. For the obstructions in
the construction of a structure of weight zero see `hasWeight_obstructionOperation`. -/
theorem HasWeight.commutator (h : Compatible 𝒲 𝒰) {m n e e' : ℤ} {f g : GSym 𝒲 →ₗ[k] W}
    (hf : IsHomog (gr 𝒲) 𝒲 m f) (hg : IsHomog (gr 𝒲) 𝒲 n g) (hf' : HasWeight 𝒲 𝒰 𝒰 e f)
    (hg' : HasWeight 𝒲 𝒰 𝒰 e' g) :
    GSym.coder f ∘ₗ GSym.coder g - (m * n).negOnePow • (GSym.coder g ∘ₗ GSym.coder f) =
        GSym.coder (f ∘ₗ GSym.coder g - (m * n).negOnePow • (g ∘ₗ GSym.coder f)) ∧
      HasWeight 𝒲 𝒰 𝒰 (e + e')
        (f ∘ₗ GSym.coder g - (m * n).negOnePow • (g ∘ₗ GSym.coder f)) := by
  refine ⟨coder_bracket hf hg, fun D c hc ↦ sub_mem ?_ (units_smul_mem _ _ ?_)⟩
  · rw [add_comm e]
    exact hf'.comp (hg'.coder h hg) D c hc
  · exact hg'.comp (hf'.coder h hf) D c hc

end Words

/-! ### The total Euler field -/

section Functions

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒲] [Decomposition 𝒰]
  {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} [Decomposition 𝒜]

variable (𝒲 𝒰 𝒜) in
/-- **The total Euler field** of Section 8 of the paper, as an operator on the functions of the
graded bundle. These functions are the multilinear cochains `φ`, linear maps from the words in the
sections to the algebra `A` of functions on the base; the formula defines the operator on all linear
maps. The value of `Ẽ φ` on a word `c` is `E (φ c) - φ (θ c)`, where `E` multiplies the elements of
`A` of weight `d` by `d`, and `θ` multiplies the words of total weight `D` by `D`. -/
abbrev totalEulerField : (GSym 𝒲 →ₗ[k] A) →ₗ[k] GSym 𝒲 →ₗ[k] A :=
  linearField 𝒲 (eulerOperator 𝒜) (eulerOperator 𝒰)

/-- The Euler operator of the weights of an algebra is a derivation. -/
theorem eulerOperator_mul (mul : ∀ {d e a b}, a ∈ 𝒜 d → b ∈ 𝒜 e → a * b ∈ 𝒜 (d + e)) (a b : A) :
    eulerOperator 𝒜 (a * b) = eulerOperator 𝒜 a * b + a * eulerOperator 𝒜 b := by
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' h h' => simp only [add_mul, map_add, h, h']; abel
  | @homogeneous d a =>
    induction b using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add b b' h h' => simp only [mul_add, map_add, h, h']; abel
    | @homogeneous e b =>
      rw [eulerOperator_of_mem (mul a.2 b.2), eulerOperator_of_mem a.2, eulerOperator_of_mem b.2,
        smul_mul_assoc, mul_smul_comm, add_smul]

/-- The total Euler field preserves the degrees of the functions. -/
theorem isHomog_totalEulerField (h : Compatible 𝒲 𝒰) {𝒟 : ℤ → Submodule k A}
    (h' : Compatible 𝒟 𝒜) {n : ℤ} {φ : GSym 𝒲 →ₗ[k] A} (hφ : IsHomog (gr 𝒲) 𝒟 n φ) :
    IsHomog (gr 𝒲) 𝒟 n (totalEulerField 𝒲 𝒰 𝒜 φ) :=
  isHomog_linearField (isHomog_eulerOperator h) (isHomog_eulerOperator h') hφ

/-- **The total Euler field is a derivation** of degree zero of the algebra of functions of the
graded bundle. -/
theorem totalEulerField_cup (h : Compatible 𝒲 𝒰)
    (mul : ∀ {d e a b}, a ∈ 𝒜 d → b ∈ 𝒜 e → a * b ∈ 𝒜 (d + e)) (m : ℤ) (φ ψ : GSym 𝒲 →ₗ[k] A) :
    totalEulerField 𝒲 𝒰 𝒜 (cup m φ ψ) =
      cup m (totalEulerField 𝒲 𝒰 𝒜 φ) ψ + cup m φ (totalEulerField 𝒲 𝒰 𝒜 ψ) :=
  linearField_cup (isHomog_eulerOperator h) (eulerOperator_mul mul) m φ ψ

end Functions

/-! ### The homological vector field -/

section Differential

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}
  {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰] {𝒜 : ℤ → Submodule k A} [Decomposition 𝒜]

/-- The weights of an anchor as an equation: the anchors have weight zero if and only if `Q` maps
the action of the Euler operator on the functions of the base to the action of the total Euler
field. -/
theorem forall_hasWeight_Q_iff [Algebra ℚ k] (h : Compatible 𝓦.gr 𝒰)
    (Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) :
    (∀ d, ∀ a ∈ 𝒜 d, HasWeight 𝓦.gr 𝒰 𝒜 d (Q a)) ↔
      totalEulerField 𝓦.gr 𝒰 𝒜 ∘ₗ Q = Q ∘ₗ eulerOperator 𝒜 := by
  have key {d : ℤ} {a : A} (ha : a ∈ 𝒜 d) : HasWeight 𝓦.gr 𝒰 𝒜 d (Q a) ↔
      (totalEulerField 𝓦.gr 𝒰 𝒜 ∘ₗ Q) a = (Q ∘ₗ eulerOperator 𝒜) a := by
    rw [hasWeight_iff_eulerOperator h, LinearMap.comp_apply, LinearMap.comp_apply,
      eulerOperator_of_mem ha, map_zsmul]
    rfl
  exact ⟨fun hQ ↦ hom_ext_of_mem (𝒲 := 𝒜) fun d a ha ↦ (key ha).1 (hQ d a ha),
    fun e d a ha ↦ (key ha).2 (LinearMap.congr_fun e a)⟩

/-- **The total Euler field commutes with the homological vector field of a structure of weight
zero.** -/
theorem totalEulerField_ceD_of_hasWeight [Algebra ℚ k] (h : Compatible 𝓦.gr 𝒰)
    {s : PreLInfAlgebroid 𝓦} (hq : HasWeight 𝓦.gr 𝒰 𝒰 0 s.q)
    (hQ : ∀ d, ∀ a ∈ 𝒜 d, HasWeight 𝓦.gr 𝒰 𝒜 d (s.Q a)) (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A) :
    totalEulerField 𝓦.gr 𝒰 𝒜 (s.ceD n φ) = s.ceD n (totalEulerField 𝓦.gr 𝒰 𝒜 φ) := by
  rw [hasWeight_iff_eulerOperator h, zero_smul, sub_eq_zero] at hq
  exact linearField_ceD_comm (isHomog_eulerOperator h) hq ((forall_hasWeight_Q_iff h _).1 hQ) n φ

/-- **Weights as eigenvalues of the commutator with the total Euler field.** Let `𝓦` be graded
projective and let the ground ring contain `ℚ`. Composition with the coderivation of an operation
`f` is, up to a sign, the vertical vector field with the components `f`. The operation has the
weight `v` if and only if the commutator of the total Euler field with this vector field is `v`
times the vector field. -/
theorem hasWeight_iff_totalEulerField_comp_coder [IsScalarTower k A W] [Algebra ℚ k]
    (h : Compatible 𝓦.gr 𝒰) (𝓑 : DualBasis 𝓦) {m v : ℤ} {f : GSym 𝓦.gr →ₗ[k] W}
    (hf : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr m f) :
    HasWeight 𝓦.gr 𝒰 𝒰 v f ↔
      ∀ (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ → IsLin 𝓦 n φ →
        totalEulerField 𝓦.gr 𝒰 𝒜 (φ ∘ₗ GSym.coder f) -
          totalEulerField 𝓦.gr 𝒰 𝒜 φ ∘ₗ GSym.coder f = v • (φ ∘ₗ GSym.coder f) :=
  (hasWeight_iff_eulerOperator h).trans
    (linearField_comp_coder_iff (isHomog_eulerOperator h) 𝓑 hf).symm

/-- **A structure has weight zero if and only if its homological vector field commutes with the
total Euler field.** Let `𝓦` be graded projective and let the ground ring contain `ℚ`. Then the
Chevalley–Eilenberg differential of a structure commutes with the total Euler field on all functions
of the graded bundle if and only if all brackets and all anchors have weight zero. For the anchors
this means that the function `Q a` has the weight `d` if the function `a` of the base has the
weight `d`. -/
theorem commute_totalEulerField_ceD_iff [IsScalarTower k A W] [Algebra ℚ k]
    (h : Compatible 𝓦.gr 𝒰) (𝓑 : DualBasis 𝓦) (s : PreLInfAlgebroid 𝓦) :
    (∀ (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ → IsLin 𝓦 n φ →
        totalEulerField 𝓦.gr 𝒰 𝒜 (s.ceD n φ) = s.ceD n (totalEulerField 𝓦.gr 𝒰 𝒜 φ)) ↔
      HasWeight 𝓦.gr 𝒰 𝒰 0 s.q ∧ ∀ d, ∀ a ∈ 𝒜 d, HasWeight 𝓦.gr 𝒰 𝒜 d (s.Q a) := by
  rw [commute_linearField_ceD_iff (isHomog_eulerOperator h) 𝓑, forall_hasWeight_Q_iff h,
    hasWeight_iff_eulerOperator h, zero_smul, sub_eq_zero]

/-! ### Morphisms -/

section Morphisms

variable [Algebra ℚ k] {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W']
  [IsScalarTower k A W'] {𝓦' : GrModule 𝓐 W'} {𝒰' : ℤ → Submodule k W'} [Decomposition 𝒰']

/-- **Morphisms of weight zero and the total Euler fields.** Let the target be graded projective and
let the ground ring contain `ℚ`. The Taylor coefficients of an `L∞`-morphism have weight zero if and
only if the pullback of functions along the morphism intertwines the total Euler fields of the two
graded bundles. -/
theorem hasWeight_zero_iff_totalEulerField_comp_expo (h : Compatible 𝓦.gr 𝒰)
    (𝓑 : DualBasis 𝓦') {Φ : GSym 𝓦.gr →ₗ[k] W'} (hΦ : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 Φ)
    (hΦ1 : Φ 1 = 0) :
    HasWeight 𝓦.gr 𝒰 𝒰' 0 Φ ↔
      ∀ (n : ℤ) (φ : GSym 𝓦'.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦'.gr) 𝓐.gr n φ → IsLin 𝓦' n φ →
        totalEulerField 𝓦.gr 𝒰 𝒜 (φ ∘ₗ GSym.expo Φ) =
          totalEulerField 𝓦'.gr 𝒰' 𝒜 φ ∘ₗ GSym.expo Φ := by
  rw [linearField_comp_expo_iff (isHomog_eulerOperator h) 𝓑 hΦ hΦ1, hasWeight_iff_eulerOperator h,
    zero_smul, sub_eq_zero]

end Morphisms

/-! ### Multilinear functions -/

/-- The Euler operators are compatible with the multiplication by scalars. -/
theorem eulerOperator_smul (smul_mem : ∀ {d e a x}, a ∈ 𝒜 d → x ∈ 𝒰 e → a • x ∈ 𝒰 (d + e)) (a : A)
    (x : W) :
    eulerOperator 𝒰 (a • x) = eulerOperator 𝒜 a • x + a • eulerOperator 𝒰 x := by
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' h h' => simp only [add_smul, map_add, h, h']; abel
  | @homogeneous d a =>
    induction x using Decomposition.inductionOn 𝒰 with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
    | @homogeneous e x =>
      rw [eulerOperator_of_mem (smul_mem a.2 x.2), eulerOperator_of_mem a.2,
        eulerOperator_of_mem x.2, smul_assoc, smul_comm (a : A) e, add_smul]

/-- The total Euler field maps multilinear functions to multilinear functions. -/
theorem isLin_totalEulerField (h : IsWeightedModule 𝒜 𝓦 𝒰) (h' : Compatible 𝓐.gr 𝒜)
    (mul : ∀ {d e a b}, a ∈ 𝒜 d → b ∈ 𝒜 e → a * b ∈ 𝒜 (d + e)) {n : ℤ} {φ : GSym 𝓦.gr →ₗ[k] A}
    (hφ : IsLin 𝓦 n φ) : IsLin 𝓦 n (totalEulerField 𝓦.gr 𝒰 𝒜 φ) :=
  isLin_linearField (isHomog_eulerOperator h') (isHomog_eulerOperator h.compatible)
    (eulerOperator_mul mul) (eulerOperator_smul h.smul_mem) hφ

end Differential

end Resolution
