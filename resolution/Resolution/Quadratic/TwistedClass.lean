module

public import Resolution.Quadratic.CircleKTheory
public import Resolution.Quadratic.Twisted
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The class of the twisted family in the real K-theory of the circle

Let `L` be the Möbius line bundle over the circle, and let `V = ℝ² ⊕ L`. By Proposition 9.5 of the
paper the foliation of the quadratic form `g ⊕ a g_L` on `V` has a resolution by the pullbacks of
`⋀² V` and `⋀³ V`, but near the zero section it has no finite resolution by trivial bundles. In
`Twisted.lean` the obstruction is the determinant of the holonomies. This file contains the
obstruction in `KO⁰(S¹)`, the virtual bundle `[⋀² V] - [⋀³ V] = [ℝ] + [L]`. The bundles over the
circle are given by their holonomies, as in `CircleBundle.lean`.

* `twisted_virtual_class`: this equation holds, the first Stiefel–Whitney class of the element is
  not trivial, and the element is not an alternating sum of classes of trivial bundles.
* `IsTwistedResolution.sum_koClass`: let bundles that are given by orthogonal holonomies be a finite
  resolution of the foliation on a neighborhood of the zero section. Then the alternating sum of the
  classes of the bundles on the zero section is this element. So at least one of the bundles is not
  isomorphic to a trivial bundle (`IsTwistedResolution.exists_nontrivial`). It is not proved that
  every vector bundle on a tube around the zero section is isomorphic to a bundle of this kind.

The second statement is a case of a general one (`sum_koClass_of_homology`) on finite complexes of
bundles over the circle whose homology is a bundle in the degrees zero and one and vanishes in the
higher degrees: in `KO⁰(S¹)` the alternating sum of the terms is the difference of the two homology
bundles. The paper splits the complex into short exact sequences of bundles. Here both sides are
compared by the rank and the first Stiefel–Whitney class, which determine an element of `KO⁰(S¹)`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace
open scoped Matrix MatrixGroups

namespace Resolution

/-! ### The classes of the exterior powers -/

/-- The holonomy of the exterior power `⋀ᵏ E` of the bundle `E` with the holonomy `A`: the matrix of
the linear map `⋀ᵏ A` in the basis of the exterior products `e_{i₁} ∧ ⋯ ∧ e_{iₖ}`, `i₁ < ⋯ < iₖ`.
In the description of bundles by holonomies this is the definition of the exterior power. -/
def exteriorPowerHolonomy {n : Type} [Fintype n] [LinearOrder n] (k : ℕ) :
    GL n ℝ →* GL (Set.powersetCard n k) ℝ :=
  Units.map
    { toFun := fun A ↦ LinearMap.toMatrix ((Pi.basisFun ℝ n).exteriorPower k)
        ((Pi.basisFun ℝ n).exteriorPower k) (exteriorPower.map k A.mulVecLin)
      map_one' := by rw [Matrix.mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]
      map_mul' := fun A B ↦ by
        rw [Matrix.mulVecLin_mul, exteriorPower.map_comp, ← LinearMap.toMatrix_comp] }

/-- If a linear isomorphism `φ` from `ℝⁿ` to `W` takes the matrix `A` to the linear map `f`, then
the matrix of `f` in a basis of `W` and the matrix `A` are the holonomies of isomorphic bundles. -/
private theorem twistedClass_iso {n ι W : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] [AddCommGroup W] [Module ℝ W] (b : Module.Basis ι ℝ W) {f : W →ₗ[ℝ] W}
    {A : Matrix n n ℝ} {φ : (n → ℝ) →ₗ[ℝ] W} (bij : Function.Bijective φ)
    (h : ∀ w, f (φ w) = φ (A *ᵥ w)) : HolonomyIso (LinearMap.toMatrix b b f) A := by
  let e := LinearEquiv.ofBijective φ bij
  let c := Pi.basisFun ℝ n
  have matrix : LinearMap.toMatrix c c A.mulVecLin = A := by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
  refine (HolonomyIso.of_mul_eq (P := LinearMap.toMatrix c b φ)
    (Q := LinearMap.toMatrix b c e.symm.toLinearMap) ?_ ?_ ?_).symm
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id c]
    congr 1
    exact LinearMap.ext e.symm_apply_apply
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    exact LinearMap.ext e.apply_symm_apply
  · rw [← LinearMap.toMatrix_comp]
    conv_lhs => rw [← matrix, ← LinearMap.toMatrix_comp]
    congr 1
    exact LinearMap.ext fun w ↦ (h w).symm

/-- The holonomy `diag(1, 1, -1)` of the bundle `V = ℝ² ⊕ L` as an element of the general linear
group. -/
def twistHolonomy : GL (Fin 3) ℝ := ⟨twist, twist, twist_mul_twist, twist_mul_twist⟩

/-- The bundle `V` is the direct sum of the trivial bundle `ℝ²` and the Möbius line bundle `L`. The
holonomy of `L` is `-1`. -/
theorem koClass_twistHolonomy :
    koClass twistHolonomy = koClass (1 : GL (Fin 2) ℝ) + koClass (-1 : GL (Fin 1) ℝ) := by
  have sign : detSign twistHolonomy = -1 := detSign_of_neg <| by
    change twist.det < 0
    simp [twist, Fin.prod_univ_three]
  ext
  · simp [koRank_koClass]
  · simp [stiefelWhitney_koClass, detSign_neg_one, sign]

/-- The bundles of the resolution by exterior powers are exterior powers of `V`: the matrix
`exteriorHolonomy i` of `TwistedModel.lean` is a holonomy of `⋀ⁱ⁺² V`. -/
theorem holonomyIso_exteriorHolonomy (i : ℕ) :
    HolonomyIso (exteriorPowerHolonomy (i + 2) twistHolonomy).val (exteriorHolonomy i) := by
  match i with
  | 0 => exact twistedClass_iso _ (bivector_bijective ℝ) map_twist_bivector
  | 1 => exact twistedClass_iso _ (trivector_bijective ℝ) map_twist_trivector
  | i + 2 =>
    have : IsEmpty (Set.powersetCard (Fin 3) (i + 2 + 2)) := ⟨fun s ↦ by
      have := s.val.card_le_univ
      rw [Set.powersetCard.card_eq, Fintype.card_fin] at this
      lia⟩
    exact .of_mul_eq (P := 0) (Q := 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)

/-- In the basis `e₂ ∧ e₃`, `e₃ ∧ e₁`, `e₁ ∧ e₂` the holonomy of `⋀² V` is `diag(-1, -1, 1)`. -/
private theorem twistedClass_two : ∃ A : GL (Fin 3) ℝ, A.val = Matrix.diagonal ![-1, -1, 1] ∧
    koClass (exteriorPowerHolonomy 2 twistHolonomy) = koClass A :=
  ⟨.mkOfDetNeZero (Matrix.diagonal ![-1, -1, 1]) (by simp [Fin.prod_univ_three]), rfl,
    koClass_eq_iff.mpr (holonomyIso_exteriorHolonomy 0)⟩

/-- `⋀² V = ℝ ⊕ L ⊕ L`. -/
theorem koClass_exteriorPower_two :
    koClass (exteriorPowerHolonomy 2 twistHolonomy) =
      koClass (1 : GL (Fin 1) ℝ) + koClass (-1 : GL (Fin 1) ℝ) + koClass (-1 : GL (Fin 1) ℝ) := by
  obtain ⟨A, hA, eq⟩ := twistedClass_two
  have sign : detSign A = 1 := detSign_of_pos (by simp [hA, Fin.prod_univ_three])
  rw [eq]
  ext
  · simp [koRank_koClass]
  · simp [stiefelWhitney_koClass, detSign_neg_one, sign, ← ofMul_mul]

/-- `⋀³ V = L`. -/
theorem koClass_exteriorPower_three :
    koClass (exteriorPowerHolonomy 3 twistHolonomy) = koClass (-1 : GL (Fin 1) ℝ) :=
  koClass_eq_iff.mpr (holonomyIso_exteriorHolonomy 1)

/-! ### The virtual class -/

/-- The virtual bundle `[⋀² V] - [⋀³ V]` in `KO⁰(S¹)`, where `V = ℝ² ⊕ L`. -/
def twistedVirtualClass : KOCircle :=
  koClass (exteriorPowerHolonomy 2 twistHolonomy) - koClass (exteriorPowerHolonomy 3 twistHolonomy)

/-- **The virtual class of the twisted family** (proof of Proposition 9.5). Let `L` be the Möbius
line bundle over the circle and `V = ℝ² ⊕ L`. Then the following holds in `KO⁰(S¹)`.

* `[⋀² V] - [⋀³ V] = [ℝ] + [L]`.
* The first Stiefel–Whitney class of this element is `-1`, the nontrivial element of
  `H¹(S¹; ℤ/2) = {1, -1}`.
* The element is not an integral multiple of the class `[ℝ]` of the trivial line bundle.
* The element is not an alternating sum of the classes of trivial bundles. -/
theorem twisted_virtual_class :
    twistedVirtualClass = koClass (1 : GL (Fin 1) ℝ) + koClass (-1 : GL (Fin 1) ℝ) ∧
    stiefelWhitney twistedVirtualClass = .ofMul (-1) ∧
    (∀ k : ℤ, twistedVirtualClass ≠ k • koClass (1 : GL (Fin 1) ℝ)) ∧
    ∀ (length : ℕ) (rank : ℕ → ℕ), twistedVirtualClass ≠
      ∑ i ∈ Finset.range length, (-1 : ℤ) ^ i • koClass (1 : GL (Fin (rank i)) ℝ) := by
  have eq : twistedVirtualClass = koClass (1 : GL (Fin 1) ℝ) + koClass (-1 : GL (Fin 1) ℝ) := by
    rw [twistedVirtualClass, koClass_exteriorPower_two, koClass_exteriorPower_three,
      add_sub_cancel_right]
  have sign : stiefelWhitney twistedVirtualClass = .ofMul (-1) := by
    simp [eq, stiefelWhitney_koClass, detSign_neg_one]
  have ne {x : KOCircle} (h : stiefelWhitney x = 0) : twistedVirtualClass ≠ x := by
    rintro rfl
    exact absurd (sign.symm.trans h) (by decide)
  refine ⟨eq, sign, fun k ↦ ne ?_, fun length rank ↦ ne ?_⟩
  · simp [stiefelWhitney_koClass]
  · simp [stiefelWhitney_koClass]

/-! ### The class of a complex of bundles -/

/-- The dimension of the image of the last map of a finite exact sequence of vector spaces is the
alternating sum of the dimensions of the other spaces. -/
private theorem twistedClass_euler {rank : ℕ → ℕ} {k : ℕ} (top : ∀ i, k ≤ i → rank i = 0)
    {W : Type} [AddCommGroup W] [Module ℝ W] {T : (Fin (rank 0) → ℝ) →ₗ[ℝ] W}
    {d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) ℝ}
    (exT : Function.Exact (d 0).mulVec T)
    (exd : ∀ i, Function.Exact (d (i + 1)).mulVec (d i).mulVec) :
    (Module.finrank ℝ (LinearMap.range T) : ℤ) =
      ∑ i ∈ Finset.range k, (-1) ^ i * (rank i : ℤ) := by
  have sum := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at sum
  induction k generalizing W rank with
  | zero =>
    have zero := top 0 le_rfl
    rw [Finset.sum_range_zero]
    lia
  | succ k ih =>
    have step := ih (rank := fun i ↦ rank (i + 1)) (fun i hi ↦ top (i + 1) (by lia))
      (T := (d 0).mulVecLin) (d := fun i ↦ d (i + 1)) (exd 0) (fun i ↦ exd (i + 1))
      ((d 0).mulVecLin.finrank_range_add_finrank_ker.trans (Module.finrank_fin_fun ℝ))
    rw [(LinearMap.exact_iff (f := (d 0).mulVecLin)).mp exT] at sum
    rw [Finset.sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, ← step]
    rw [pow_zero, one_mul]
    lia

/-- The alternating sum of the dimensions of a finite complex whose homology is `ℝᵐ` in degree zero,
`ℝˡ` in degree one and zero in the other degrees. -/
private theorem twistedClass_rank {rank : ℕ → ℕ} {k : ℕ} (top : ∀ i, k ≤ i → rank i = 0)
    {m l : Type} [Fintype m] [Fintype l] {d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) ℝ}
    {Φ : Matrix m (Fin (rank 0)) ℝ} {Ψ : Matrix l (Fin (rank (0 + 1))) ℝ}
    (h : IsHomologyIso d Φ Ψ) :
    ∑ i ∈ Finset.range k, (-1) ^ i * (rank i : ℤ) = Fintype.card m - Fintype.card l := by
  let T : (Fin (rank (0 + 1)) → ℝ) →ₗ[ℝ] (Fin (rank 0) → ℝ) × (l → ℝ) :=
    (d 0).mulVecLin.prod Ψ.mulVecLin
  let S : (Fin (rank 0) → ℝ) × (l → ℝ) →ₗ[ℝ] (m → ℝ) :=
    Φ.mulVecLin ∘ₗ LinearMap.fst ℝ (Fin (rank 0) → ℝ) (l → ℝ)
  have exT : Function.Exact (d (0 + 1)).mulVec T := fun v ↦ by
    rw [← h.ker]
    exact Prod.ext_iff
  have euler := twistedClass_euler (rank := fun i ↦ rank (i + 1)) (k := k)
    (fun i hi ↦ top (i + 1) (by lia)) (T := T) (d := fun i ↦ d (i + 1)) exT h.higher
  have rangeT : LinearMap.range T = LinearMap.ker S := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact (h.exact _).mpr ⟨w, rfl⟩
    · intro hu
      obtain ⟨c, rfl⟩ := (h.exact u).mp hu
      obtain ⟨c', hc, hv⟩ := h.onto (v - Ψ *ᵥ c)
      exact ⟨c + c', Prod.ext (by simp [T, Matrix.mulVec_add, hc])
        (by simp [T, Matrix.mulVec_add, hv])⟩
  have rangeS : LinearMap.range S = ⊤ :=
    LinearMap.range_eq_top.mpr (h.surjective.comp Prod.fst_surjective)
  have sum := S.finrank_range_add_finrank_ker
  rw [rangeS, finrank_top, ← rangeT, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at sum
  have shift := Finset.sum_range_succ' (fun i ↦ (-1) ^ i * (rank i : ℤ)) k
  rw [Finset.sum_range_succ, top k le_rfl, Nat.cast_zero, mul_zero, add_zero] at shift
  simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, ← euler] at shift
  rw [shift, pow_zero, one_mul]
  lia

/-- The theorem below for bundles with orthogonal holonomies. -/
private theorem twistedClass_orthogonal {rank : ℕ → ℕ} {k : ℕ} (top : ∀ i, k ≤ i → rank i = 0)
    {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    {d : ∀ i, ℝ → Matrix (Fin (rank i)) (Fin (rank (i + 1))) ℝ}
    {Φ : ℝ → Matrix m (Fin (rank 0)) ℝ} {Ψ : ℝ → Matrix l (Fin (rank (0 + 1))) ℝ}
    {g : ∀ i, GL (Fin (rank i)) ℝ} {p : GL m ℝ} {r : GL l ℝ}
    (cd : ∀ i, Continuous (d i)) (cΦ : Continuous Φ) (cΨ : Continuous Ψ)
    (hg : ∀ i, (g i).val * (g i).valᵀ = 1) (hp : p.val * p.valᵀ = 1) (hr : r.val * r.valᵀ = 1)
    (hom : ∀ θ, IsHomologyIso (fun i ↦ d i θ) (Φ θ) (Ψ θ))
    (eqd : ∀ i θ, d i (θ + 1) * (g (i + 1)).val = (g i).val * d i θ)
    (eqΦ : ∀ θ, Φ (θ + 1) * (g 0).val = p.val * Φ θ)
    (eqΨ : ∀ θ, Ψ (θ + 1) * (g (0 + 1)).val = r.val * Ψ θ) :
    ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • koClass (g i) = koClass p - koClass r := by
  have pos := prod_det_pos_of_homology top cd cΦ cΨ hg hp hr hom eqd eqΦ eqΨ
  have sign : detSign p * detSign r * ∏ i ∈ Finset.range k, detSign (g i) = 1 := by
    refine Units.ext ?_
    have cast := map_prod ((SignType.castHom (α := ℤ)).comp signHom : ℝ →*₀ ℤ)
      (fun i ↦ (g i).val.det) (Finset.range k)
    rw [Units.val_mul, Units.val_mul, Units.coe_prod]
    simp only [coe_detSign]
    refine (congrArg _ cast.symm).trans ?_
    change (SignType.sign p.val.det : ℤ) * SignType.sign r.val.det *
      SignType.sign (∏ i ∈ Finset.range k, (g i).val.det) = 1
    rw [← SignType.coe_mul, ← SignType.coe_mul, ← sign_mul, ← sign_mul, sign_pos pos]
    rfl
  ext
  · simpa [koRank_koClass] using twistedClass_rank top (hom 0)
  · have term (i : ℕ) : stiefelWhitney ((-1 : ℤ) ^ i • koClass (g i)) = .ofMul (detSign (g i)) := by
      rw [map_zsmul, stiefelWhitney_koClass]
      rcases neg_one_pow_eq_or ℤ i with h | h
      · rw [h, one_zsmul]
      · rw [h, neg_one_zsmul, ← ofMul_inv, Int.units_inv_eq_self]
    simp only [map_sum, term, map_sub, stiefelWhitney_koClass]
    rw [← ofMul_prod, ← ofMul_div, Int.units_div_eq_mul, ← Int.units_inv_eq_self (∏ i ∈ _, _),
      eq_inv_of_mul_eq_one_left sign]

/-- The equation `X Y Z v = 0` for an invertible matrix `X`. -/
private theorem twistedClass_zero {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    {X X' : Matrix b b ℝ} (hX : X' * X = 1) (Y : Matrix b a ℝ) (Z : Matrix a a ℝ) (v : a → ℝ) :
    (X * Y * Z) *ᵥ v = 0 ↔ Y *ᵥ (Z *ᵥ v) = 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  have := congrArg (X' *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mulVec_zero]
    using this

/-- The image of the matrix `X Y Z'` for invertible matrices `X` and `Z'`. -/
private theorem twistedClass_range {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {X X' : Matrix b b ℝ} (hX : X' * X = 1) (hX' : X * X' = 1)
    {Z Z' : Matrix a a ℝ} (hZ : Z' * Z = 1) (Y : Matrix b a ℝ) (v : b → ℝ) :
    X' *ᵥ v ∈ Set.range Y.mulVec ↔ v ∈ Set.range (X * Y * Z').mulVec := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Z *ᵥ u, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hZ, Matrix.mul_one, ← Matrix.mulVec_mulVec, hu,
      Matrix.mulVec_mulVec, hX', Matrix.one_mulVec]
  · rintro ⟨u, rfl⟩
    refine ⟨Z' *ᵥ u, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX,
      Matrix.one_mul]

/-- The homology after a change of the bases of the terms and of the homology. -/
private theorem twistedClass_homology {rank : ℕ → ℕ} {m l : Type} [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l] {d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) ℝ}
    {Φ : Matrix m (Fin (rank 0)) ℝ} {Ψ : Matrix l (Fin (rank (0 + 1))) ℝ}
    (h : IsHomologyIso d Φ Ψ) {γ δ : ∀ i, Matrix (Fin (rank i)) (Fin (rank i)) ℝ}
    (hδ : ∀ i, δ i * γ i = 1) (hγ : ∀ i, γ i * δ i = 1) {π π' : Matrix m m ℝ} (hπ' : π' * π = 1)
    (hπ : π * π' = 1) {ρ ρ' : Matrix l l ℝ} (hρ' : ρ' * ρ = 1) (hρ : ρ * ρ' = 1) :
    IsHomologyIso (fun i ↦ γ i * d i * δ (i + 1)) (π * Φ * δ 0) (ρ * Ψ * δ (0 + 1)) where
  surjective w := by
    obtain ⟨v, hv⟩ := h.surjective (π' *ᵥ w)
    refine ⟨γ 0 *ᵥ v, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hδ, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_mulVec, hπ, Matrix.one_mulVec]
  exact v := (twistedClass_zero hπ' _ _ v).trans
    ((h.exact _).trans (twistedClass_range (hδ _) (hγ _) (hδ _) _ v))
  onto w := by
    obtain ⟨v, hv, hw⟩ := h.onto (ρ' *ᵥ w)
    refine ⟨γ (0 + 1) *ᵥ v, ?_, ?_⟩
    · rw [twistedClass_zero (hδ _), Matrix.mulVec_mulVec v, hδ, Matrix.one_mulVec, hv]
    · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hδ, Matrix.mul_one, ← Matrix.mulVec_mulVec, hw,
        Matrix.mulVec_mulVec, hρ, Matrix.one_mulVec]
  ker v := (and_congr (twistedClass_zero (hδ _) _ _ v) (twistedClass_zero hρ' _ _ v)).trans
    ((h.ker _).trans (twistedClass_range (hδ _) (hγ _) (hδ _) _ v))
  higher i v := (twistedClass_zero (hδ _) _ _ v).trans
    ((h.higher i _).trans (twistedClass_range (hδ _) (hγ _) (hδ _) _ v))

/-- A map of bundles after changes of the bases. -/
private theorem twistedClass_equivariant {a b : Type} [Fintype a] [Fintype b] {A A' : Matrix a a ℝ}
    {B B' : Matrix b b ℝ} {M M₁ : Matrix b a ℝ} {β β₁ : Matrix b b ℝ} {α α₁ : Matrix a a ℝ}
    (hM : M₁ * A = B * M) (hβ : β₁ * B = B' * β) (hα : α₁ * A' = A * α) :
    β₁ * M₁ * α₁ * A' = B' * (β * M * α) := by
  calc β₁ * M₁ * α₁ * A' = β₁ * (M₁ * A) * α := by simp only [Matrix.mul_assoc, hα]
    _ = β₁ * B * M * α := by rw [hM]; simp only [Matrix.mul_assoc]
    _ = B' * (β * M * α) := by rw [hβ]; simp only [Matrix.mul_assoc]

/-- **The class of a complex of bundles over the circle.** Let `d i θ` be the differentials of a
finite complex of bundles over the circle with the holonomies `g i`: they are continuous in `θ`, and
`d i (θ + 1) * g (i + 1) = g i * d i θ`. Suppose that the homology in degree zero is the bundle with
the holonomy `p`, by the maps `Φ θ`, that the homology in degree one is the bundle with the holonomy
`r`, by the restrictions of `Ψ θ` to the kernel of `d 0 θ`, and that the higher homology vanishes.
Then in `KO⁰(S¹)` the alternating sum of the classes of the terms is `[p] - [r]`.

It is no restriction that `Ψ θ` is defined on the whole term in degree one. The rank of `d 0 θ` is
constant, because the homology in degree zero is a bundle. So the kernels form a subbundle, which is
a direct summand, and every map of bundles on it extends to the whole term. -/
theorem sum_koClass_of_homology {rank : ℕ → ℕ} {k : ℕ} (top : ∀ i, k ≤ i → rank i = 0)
    {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    {d : ∀ i, ℝ → Matrix (Fin (rank i)) (Fin (rank (i + 1))) ℝ}
    {Φ : ℝ → Matrix m (Fin (rank 0)) ℝ} {Ψ : ℝ → Matrix l (Fin (rank (0 + 1))) ℝ}
    {g : ∀ i, GL (Fin (rank i)) ℝ} {p : GL m ℝ} {r : GL l ℝ}
    (cd : ∀ i, Continuous (d i)) (cΦ : Continuous Φ) (cΨ : Continuous Ψ)
    (hom : ∀ θ, IsHomologyIso (fun i ↦ d i θ) (Φ θ) (Ψ θ))
    (eqd : ∀ i θ, d i (θ + 1) * (g (i + 1)).val = (g i).val * d i θ)
    (eqΦ : ∀ θ, Φ (θ + 1) * (g 0).val = p.val * Φ θ)
    (eqΨ : ∀ θ, Ψ (θ + 1) * (g (0 + 1)).val = r.val * Ψ θ) :
    ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • koClass (g i) = koClass p - koClass r := by
  -- all bundles are isomorphic to bundles with orthogonal holonomies
  choose O hO iso using fun i ↦ exists_orthogonal_holonomyIso (g i)
  obtain ⟨P, hP, isoP⟩ := exists_orthogonal_holonomyIso p
  obtain ⟨R, hR, isoR⟩ := exists_orthogonal_holonomyIso r
  choose γ δ cγ cδ hδ hγ eqγ eqδ using fun i ↦ (iso i).exists_inverse
  obtain ⟨π, π', cπ, -, hπ', hπ, eqπ, -⟩ := isoP.exists_inverse
  obtain ⟨ρ, ρ', cρ, -, hρ', hρ, eqρ, -⟩ := isoR.exists_inverse
  have key := twistedClass_orthogonal top (d := fun i θ ↦ γ i θ * d i θ * δ (i + 1) θ)
    (Φ := fun θ ↦ π θ * Φ θ * δ 0 θ) (Ψ := fun θ ↦ ρ θ * Ψ θ * δ (0 + 1) θ) (g := O) (p := P)
    (r := R) (fun i ↦ ((cγ i).matrix_mul (cd i)).matrix_mul (cδ (i + 1)))
    ((cπ.matrix_mul cΦ).matrix_mul (cδ 0)) ((cρ.matrix_mul cΨ).matrix_mul (cδ (0 + 1))) hO hP hR
    (fun θ ↦ twistedClass_homology (hom θ) (fun i ↦ hδ i θ) (fun i ↦ hγ i θ) (hπ' θ) (hπ θ) (hρ' θ)
      (hρ θ))
    (fun i θ ↦ twistedClass_equivariant (eqd i θ) (eqγ i θ) (eqδ (i + 1) θ))
    (fun θ ↦ twistedClass_equivariant (eqΦ θ) (eqπ θ) (eqδ 0 θ))
    (fun θ ↦ twistedClass_equivariant (eqΨ θ) (eqρ θ) (eqδ (0 + 1) θ))
  rw [koClass_eq_iff.mpr isoP, koClass_eq_iff.mpr isoR, ← key]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [koClass_eq_iff.mpr (iso i)]

/-- **The class of a resolution** (proof of Proposition 9.5). Let bundles with orthogonal holonomies
`g i` be a finite resolution of the foliation of the form `y₁² + y₂² + a(θ) y₃²` on a neighborhood
of the zero section of `V = ℝ² ⊕ L`. The restriction of such a bundle to the zero section is the
bundle over the circle with the same holonomy. In `KO⁰(S¹)` the alternating sum of the classes of
these restrictions is `[⋀² V] - [⋀³ V]`, which does not depend on the resolution. By
`twisted_virtual_class` this is `[ℝ] + [L]`. -/
theorem IsTwistedResolution.sum_koClass {a : smoothOn (⊤ : Opens ℝ)} {U : Opens (ℝ × Coord 3)}
    {rank : ℕ → ℕ} {length : ℕ} {g : ∀ i, GL (Fin (rank i)) ℝ}
    {P : Fin (rank 0) → ℝ × Coord 3 → ℝ × Coord 3}
    {D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)}
    (h : IsTwistedResolution (quadraticModule (twistedForm a)) U
      (fun i ↦ (g i : Matrix (Fin (rank i)) (Fin (rank i)) ℝ)) P D)
    (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U) (top : ∀ i, length ≤ i → rank i = 0) :
    ∑ i ∈ Finset.range length, (-1 : ℤ) ^ i • koClass (g i) = twistedVirtualClass := by
  have smooth (j) (θ : ℝ) : SmoothNear (P j) (θ, 0) := h.smooth j _ (zero θ)
  obtain ⟨A, hA, eq⟩ := twistedClass_two
  rw [twistedVirtualClass, eq, koClass_exteriorPower_three]
  exact sum_koClass_of_homology top (fun i ↦ continuous_alongZero zero (D i))
    (continuous_leading smooth) (continuous_secondary smooth zero (D 0))
    (h.homology_zeroSection zero) (h.alongZero_add_one zero)
    (by rw [hA]; exact h.leading_add_one zero)
    (fun θ ↦ by rw [h.secondary_add_one zero, Units.val_neg, Units.val_one, Matrix.neg_mul,
      Matrix.one_mul])

/-- In every finite resolution of the foliation on a neighborhood of the zero section by bundles
with orthogonal holonomies there is a bundle whose restriction to the zero section is not isomorphic
to a trivial bundle. -/
theorem IsTwistedResolution.exists_nontrivial {a : smoothOn (⊤ : Opens ℝ)} {U : Opens (ℝ × Coord 3)}
    {rank : ℕ → ℕ} {length : ℕ} {g : ∀ i, GL (Fin (rank i)) ℝ}
    {P : Fin (rank 0) → ℝ × Coord 3 → ℝ × Coord 3}
    {D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)}
    (h : IsTwistedResolution (quadraticModule (twistedForm a)) U
      (fun i ↦ (g i : Matrix (Fin (rank i)) (Fin (rank i)) ℝ)) P D)
    (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U) (top : ∀ i, length ≤ i → rank i = 0) :
    ∃ i < length, ¬ HolonomyIso (g i : Matrix (Fin (rank i)) (Fin (rank i)) ℝ)
      (1 : Matrix (Fin (rank i)) (Fin (rank i)) ℝ) := by
  by_contra! trivial
  refine twisted_virtual_class.2.2.2 length rank ?_
  rw [← h.sum_koClass zero top]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg _ ?_
  exact koClass_eq_iff.mpr (trivial i (Finset.mem_range.mp hi))

end Resolution
