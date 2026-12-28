module

public import BanachK.KNegOne
public import BanachK.Whitehead

/-!
# Patching idempotents over pullback squares

Consider a pullback square of rings
```
A  --j₁-->  A₁
|           |
j₂          f₁
v           v
A₂ --f₂-->  A₀
```
Suppose that every matrix `whitehead u v` over `A₀` is the product of an invertible matrix from `A₂`
and an invertible matrix from `A₁` (`Factors`). Then classes in `K₀(A₁)` and `K₀(A₂)` which agree in
`K₀(A₀)` come from one class in `K₀(A)` (`KZero.exists_of_factors`). The condition holds when
`A₁ → A₀` is surjective (`Factors.of_surjective`).

If `A₁ → A₀` has a ring section, then `K₀(A) → K₀(A₁) × K₀(A₂)` is injective
(`KZero.eq_zero_of_split`), and so is the map on `K₋₁` (`KNegOne.eq_zero_of_split`).
-/

@[expose] public section

namespace BanachK

open Matrix Polynomial LaurentPolynomial

variable {A A₁ A₂ A₀ : Type*} [Ring A] [Ring A₁] [Ring A₂] [Ring A₀]
variable {j₁ : A →+* A₁} {j₂ : A →+* A₂} {f₁ : A₁ →+* A₀} {f₂ : A₂ →+* A₀}
variable {m n : Type*} [Fintype m] [Fintype n]

/-- A commutative square of rings in which `A` is the fibre product of `A₁` and `A₂`. -/
structure PullbackSquare (j₁ : A →+* A₁) (j₂ : A →+* A₂) (f₁ : A₁ →+* A₀) (f₂ : A₂ →+* A₀) :
    Prop where
  /-- The square commutes. -/
  comm : ∀ a, f₁ (j₁ a) = f₂ (j₂ a)
  /-- Elements of `A₁` and `A₂` with the same image in `A₀` come from `A`. -/
  exists_lift : ∀ a₁ a₂, f₁ a₁ = f₂ a₂ → ∃ a, j₁ a = a₁ ∧ j₂ a = a₂
  /-- An element of `A` is determined by its images in `A₁` and `A₂`. -/
  ext : ∀ a b, j₁ a = j₁ b → j₂ a = j₂ b → a = b

namespace PullbackSquare

omit [Fintype m] [Fintype n] in
theorem exists_matrix (sq : PullbackSquare j₁ j₂ f₁ f₂) (M₁ : Matrix m n A₁) (M₂ : Matrix m n A₂)
    (h : M₁.map f₁ = M₂.map f₂) : ∃ M : Matrix m n A, M.map j₁ = M₁ ∧ M.map j₂ = M₂ := by
  choose M hM₁ hM₂ using fun i j ↦ sq.exists_lift (M₁ i j) (M₂ i j) (congrFun (congrFun h i) j)
  exact ⟨M, by ext i j; exact hM₁ i j, by ext i j; exact hM₂ i j⟩

omit [Fintype m] [Fintype n] in
theorem matrix_ext (sq : PullbackSquare j₁ j₂ f₁ f₂) {M N : Matrix m n A}
    (h₁ : M.map j₁ = N.map j₁) (h₂ : M.map j₂ = N.map j₂) : M = N := by
  ext i j
  exact sq.ext _ _ (congrFun (congrFun h₁ i) j) (congrFun (congrFun h₂ i) j)

theorem exists_idempotent (sq : PullbackSquare j₁ j₂ f₁ f₂) {p₁ : Matrix m m A₁}
    {p₂ : Matrix m m A₂} (hp₁ : IsIdempotentElem p₁) (hp₂ : IsIdempotentElem p₂)
    (h : p₁.map f₁ = p₂.map f₂) :
    ∃ p : Matrix m m A, IsIdempotentElem p ∧ p.map j₁ = p₁ ∧ p.map j₂ = p₂ := by
  obtain ⟨p, h₁, h₂⟩ := sq.exists_matrix p₁ p₂ h
  refine ⟨p, sq.matrix_ext ?_ ?_, h₁, h₂⟩
  · rw [Matrix.map_mul, h₁, hp₁.eq]
  · rw [Matrix.map_mul, h₂, hp₂.eq]

/-- Invertible matrices over `A₁` and `A₂` with the same image over `A₀` come from an invertible
matrix over `A`. -/
theorem exists_unit [DecidableEq m] (sq : PullbackSquare j₁ j₂ f₁ f₂) (g₁ : (Matrix m m A₁)ˣ)
    (g₂ : (Matrix m m A₂)ˣ) (h : mapUnit f₁ g₁ = mapUnit f₂ g₂) :
    ∃ g : (Matrix m m A)ˣ, mapUnit j₁ g = g₁ ∧ mapUnit j₂ g = g₂ := by
  have h' : mapUnit f₁ g₁⁻¹ = mapUnit f₂ g₂⁻¹ := by rw [map_inv, h, map_inv]
  obtain ⟨M, h₁, h₂⟩ := sq.exists_matrix g₁.val g₂.val (congrArg Units.val h)
  obtain ⟨M', h₁', h₂'⟩ := sq.exists_matrix g₁⁻¹.val g₂⁻¹.val (congrArg Units.val h')
  refine ⟨⟨M, M', sq.matrix_ext ?_ ?_, sq.matrix_ext ?_ ?_⟩, Units.ext h₁, Units.ext h₂⟩
  · rw [Matrix.map_mul, h₁, h₁', Units.mul_inv, Matrix.map_one _ (map_zero j₁) (map_one j₁)]
  · rw [Matrix.map_mul, h₂, h₂', Units.mul_inv, Matrix.map_one _ (map_zero j₂) (map_one j₂)]
  · rw [Matrix.map_mul, h₁, h₁', Units.inv_mul, Matrix.map_one _ (map_zero j₁) (map_one j₁)]
  · rw [Matrix.map_mul, h₂, h₂', Units.inv_mul, Matrix.map_one _ (map_zero j₂) (map_one j₂)]

/-- Monoid rings over a pullback square form a pullback square. -/
theorem addMonoidAlgebra (M : Type*) [AddMonoid M] (sq : PullbackSquare j₁ j₂ f₁ f₂) :
    PullbackSquare (AddMonoidAlgebra.mapRingHom M j₁) (AddMonoidAlgebra.mapRingHom M j₂)
      (AddMonoidAlgebra.mapRingHom M f₁) (AddMonoidAlgebra.mapRingHom M f₂) where
  comm a := by
    ext n
    simp [sq.comm]
  exists_lift a₁ a₂ h := by
    classical
    have h' (n : M) : f₁ (a₁.coeff n) = f₂ (a₂.coeff n) := by simpa using congr(($h).coeff n)
    choose c hc₁ hc₂ using fun n ↦ sq.exists_lift _ _ (h' n)
    refine ⟨.ofCoeff (Finsupp.onFinset (a₁.coeff.support ∪ a₂.coeff.support) c fun n hn ↦ ?_),
      ?_, ?_⟩
    · by_contra hcon
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hcon
      exact hn (sq.ext _ _ (by rw [hc₁, hcon.1, map_zero]) (by rw [hc₂, hcon.2, map_zero]))
    · ext n
      simp [hc₁]
    · ext n
      simp [hc₂]
  ext a b h₁ h₂ := by
    ext n
    exact sq.ext _ _ (by simpa using congr(($h₁).coeff n)) (by simpa using congr(($h₂).coeff n))

/-- Laurent polynomial rings over a pullback square form a pullback square. -/
theorem laurent (sq : PullbackSquare j₁ j₂ f₁ f₂) :
    PullbackSquare (laurentMap j₁) (laurentMap j₂) (laurentMap f₁) (laurentMap f₂) :=
  sq.addMonoidAlgebra ℤ

/-- Polynomial rings over a pullback square form a pullback square. -/
theorem poly (sq : PullbackSquare j₁ j₂ f₁ f₂) :
    PullbackSquare (polyMap j₁) (polyMap j₂) (polyMap f₁) (polyMap f₂) :=
  sq.addMonoidAlgebra ℕ

end PullbackSquare

/-- Every matrix `whitehead u v` over `A₀` is a product of an invertible matrix from `A₂` and an
invertible matrix from `A₁`. -/
def Factors (f₁ : A₁ →+* A₀) (f₂ : A₂ →+* A₀) : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (u : Matrix n m A₀) (v : Matrix m n A₀),
    ∃ (g₁ : (Matrix (m ⊕ n) (m ⊕ n) A₁)ˣ) (g₂ : (Matrix (m ⊕ n) (m ⊕ n) A₂)ˣ),
      whitehead u v = mapUnit f₂ g₂ * mapUnit f₁ g₁

/-- If `f₁` is surjective, every matrix over `A₀` lifts to `A₁`, so `Factors f₁ f₂` holds. -/
theorem Factors.of_surjective (hf : Function.Surjective f₁) : Factors f₁ f₂ := by
  intro m n _ _ _ _ u v
  have e {a b : Type} (M : Matrix a b A₀) : (M.map (Function.surjInv hf)).map f₁ = M := by
    ext i j
    exact Function.surjInv_eq hf _
  exact ⟨whitehead (u.map (Function.surjInv hf)) (v.map (Function.surjInv hf)), 1, by
    rw [mapUnit_whitehead, e, e, map_one, one_mul]⟩

/-- Patching for idempotents whose images over `A₀` are equivalent, in a square which satisfies
`Factors`. -/
theorem exists_patch (sq : PullbackSquare j₁ j₂ f₁ f₂) (hF : Factors f₁ f₂) {m n : Type}
    [Fintype m] [Fintype n] {q₁ : Matrix m m A₁} {q₂ : Matrix n n A₂} (hq₁ : IsIdempotentElem q₁)
    (hq₂ : IsIdempotentElem q₂) (h : IdemEquiv (q₁.map f₁) (q₂.map f₂)) :
    ∃ (c : Matrix (m ⊕ n) (m ⊕ n) A) (hc : IsIdempotentElem c),
      KZero.map j₁ (KZero.cls c hc) = KZero.cls q₁ hq₁ ∧
        KZero.map j₂ (KZero.cls c hc) = KZero.cls q₂ hq₂ := by
  classical
  obtain ⟨v, u, hvu, huv⟩ := h
  have hW := whitehead_conj (isIdempotentElem_map f₁ hq₁) (isIdempotentElem_map f₂ hq₂) hvu huv
  obtain ⟨g₁, g₂, hg⟩ := hF m n u v
  have hE₁ : IsIdempotentElem (fromBlocks q₁ 0 0 (0 : Matrix n n A₁)) :=
    isIdempotentElem_fromBlocks hq₁ .zero
  have hE₂ : IsIdempotentElem (fromBlocks (0 : Matrix m m A₂) 0 0 q₂) :=
    isIdempotentElem_fromBlocks .zero hq₂
  -- the conjugates of these idempotents by `g₁` and by the inverse of `g₂` agree over `A₀`
  have hc₁ := isIdempotentElem_conj hE₁ g₁
  have hc₂ := isIdempotentElem_conj hE₂ g₂⁻¹
  have hc : (g₁.val * fromBlocks q₁ 0 0 0 * g₁⁻¹.val).map f₁ =
      (g₂⁻¹.val * fromBlocks 0 0 0 q₂ * g₂⁻¹⁻¹.val).map f₂ := by
    have hB₁ : (fromBlocks q₁ 0 0 (0 : Matrix n n A₁)).map f₁ = fromBlocks (q₁.map f₁) 0 0 0 := by
      rw [map_fromBlocks_diag, Matrix.map_zero _ (map_zero f₁)]
    have hB₂ : (fromBlocks (0 : Matrix m m A₂) 0 0 q₂).map f₂ = fromBlocks 0 0 0 (q₂.map f₂) := by
      rw [map_fromBlocks_diag, Matrix.map_zero _ (map_zero f₂)]
    simp only [Matrix.map_mul, hB₁, hB₂, ← val_mapUnit, map_inv, inv_inv]
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, Units.eq_inv_mul_iff_mul_eq, ← mul_assoc,
      ← Units.val_mul, ← hg]
    exact hW
  obtain ⟨c, hcid, h₁, h₂⟩ := sq.exists_idempotent hc₁ hc₂ hc
  refine ⟨c, hcid, ?_, ?_⟩
  · rw [KZero.map_cls]
    refine KZero.cls_eq_of_equiv _ _ ?_
    rw [h₁]
    exact (IdemEquiv.of_isConj hE₁ ⟨g₁, (Units.inv_mul_cancel_right _ _).symm⟩).symm.trans hc₁ hq₁
      (.fromBlocks_zero hq₁)
  · rw [KZero.map_cls]
    refine KZero.cls_eq_of_equiv _ _ ?_
    rw [h₂]
    exact (IdemEquiv.of_isConj hE₂ ⟨_, (Units.inv_mul_cancel_right _ _).symm⟩).symm.trans hc₂ hq₂
      (.zero_fromBlocks hq₂)

/-- Patching for `K₀`: if the square satisfies `Factors`, classes over `A₁` and `A₂` with the same
image over `A₀` come from `A`. -/
theorem KZero.exists_of_factors (sq : PullbackSquare j₁ j₂ f₁ f₂) (hF : Factors f₁ f₂)
    (x₁ : KZero A₁) (x₂ : KZero A₂) (h : KZero.map f₁ x₁ = KZero.map f₂ x₂) :
    ∃ x : KZero A, KZero.map j₁ x = x₁ ∧ KZero.map j₂ x = x₂ := by
  obtain ⟨k₁, p₁, hp₁, i₁, rfl⟩ := KZero.exists_eq_cls_sub x₁
  obtain ⟨k₂, p₂, hp₂, i₂, rfl⟩ := KZero.exists_eq_cls_sub x₂
  have hP₁ : IsIdempotentElem (fromBlocks p₁ 0 0 (1 : Matrix (Fin i₂) (Fin i₂) A₁)) :=
    isIdempotentElem_fromBlocks hp₁ .one
  have hP₂ : IsIdempotentElem (fromBlocks p₂ 0 0 (1 : Matrix (Fin i₁) (Fin i₁) A₂)) :=
    isIdempotentElem_fromBlocks hp₂ .one
  have hP : KZero.map f₁ (KZero.cls _ hP₁) = KZero.map f₂ (KZero.cls _ hP₂) := by
    rw [map_sub, map_sub, KZero.map_free, KZero.map_free, sub_eq_sub_iff_add_eq_add] at h
    rwa [KZero.cls_fromBlocks_one, KZero.cls_fromBlocks_one, map_add, map_add, KZero.map_free,
      KZero.map_free]
  rw [KZero.map_cls, KZero.map_cls, KZero.cls_eq_cls_iff] at hP
  obtain ⟨k, hk⟩ := hP
  rw [← map_fromBlocks_one, ← map_fromBlocks_one] at hk
  obtain ⟨c, hc, h₁, h₂⟩ := exists_patch sq hF (isIdempotentElem_fromBlocks hP₁ .one)
    (isIdempotentElem_fromBlocks hP₂ .one) hk
  refine ⟨KZero.cls c hc - KZero.free A i₁ - KZero.free A i₂ - KZero.free A k, ?_, ?_⟩
  · simp only [map_sub, h₁, KZero.map_free, KZero.cls_fromBlocks_one]
    abel
  · simp only [map_sub, h₂, KZero.map_free, KZero.cls_fromBlocks_one]
    abel

/-- For a pullback square with a ring section of `f₁`, an idempotent over `A` which becomes
equivalent to an identity matrix over `A₁` and over `A₂` is already equivalent to it over `A`. -/
theorem IdemEquiv.one_of_split [DecidableEq n] (sq : PullbackSquare j₁ j₂ f₁ f₂) (s : A₀ →+* A₁)
    (hs : ∀ a, f₁ (s a) = a) {p : Matrix m m A}
    (h₁ : IdemEquiv (p.map j₁) (1 : Matrix n n A₁))
    (h₂ : IdemEquiv (p.map j₂) (1 : Matrix n n A₂)) : IdemEquiv p (1 : Matrix n n A) := by
  obtain ⟨u₁, v₁, huv₁, hvu₁⟩ := h₁
  obtain ⟨u₂, v₂, huv₂, hvu₂⟩ := h₂
  have hs' : ∀ {a b : Type _} (M : Matrix a b A₀), (M.map s).map f₁ = M := fun M ↦ by
    ext i j; exact hs _
  have hp₀ : (p.map j₁).map f₁ = (p.map j₂).map f₂ := by ext i j; exact sq.comm _
  have e₁ : u₁.map f₁ * v₁.map f₁ = u₂.map f₂ * v₂.map f₂ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, huv₁, huv₂, hp₀]
  have e₂ : v₁.map f₁ * u₁.map f₁ = 1 := by
    rw [← Matrix.map_mul, hvu₁]; exact Matrix.map_one f₁ f₁.map_zero f₁.map_one
  have e₃ : v₂.map f₂ * u₂.map f₂ = 1 := by
    rw [← Matrix.map_mul, hvu₂]; exact Matrix.map_one f₂ f₂.map_zero f₂.map_one
  -- the two change of basis matrices over `A₀` are inverse to each other
  have e₄ : v₁.map f₁ * u₂.map f₂ * (v₂.map f₂ * u₁.map f₁) = 1 := by
    calc v₁.map f₁ * u₂.map f₂ * (v₂.map f₂ * u₁.map f₁)
        = v₁.map f₁ * (u₂.map f₂ * v₂.map f₂) * u₁.map f₁ := by simp only [Matrix.mul_assoc]
      _ = v₁.map f₁ * u₁.map f₁ * (v₁.map f₁ * u₁.map f₁) := by
          rw [← e₁]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e₂, Matrix.one_mul]
  have e₅ : v₂.map f₂ * u₁.map f₁ * (v₁.map f₁ * u₂.map f₂) = 1 := by
    calc v₂.map f₂ * u₁.map f₁ * (v₁.map f₁ * u₂.map f₂)
        = v₂.map f₂ * (u₁.map f₁ * v₁.map f₁) * u₂.map f₂ := by simp only [Matrix.mul_assoc]
      _ = v₂.map f₂ * u₂.map f₂ * (v₂.map f₂ * u₂.map f₂) := by
          rw [e₁]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e₃, Matrix.one_mul]
  have hone : (1 : Matrix n n A₀).map s = 1 := Matrix.map_one s s.map_zero s.map_one
  have hU : (u₁ * (v₁.map f₁ * u₂.map f₂).map s).map f₁ = u₂.map f₂ := by
    rw [Matrix.map_mul, hs', ← Matrix.mul_assoc, e₁, Matrix.mul_assoc, e₃, Matrix.mul_one]
  have hV : ((v₂.map f₂ * u₁.map f₁).map s * v₁).map f₁ = v₂.map f₂ := by
    rw [Matrix.map_mul, hs', Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₃, Matrix.one_mul]
  obtain ⟨u, hu₁, hu₂⟩ := sq.exists_matrix _ _ hU
  obtain ⟨v, hv₁, hv₂⟩ := sq.exists_matrix _ _ hV
  refine ⟨u, v, sq.matrix_ext ?_ ?_, sq.matrix_ext ?_ ?_⟩
  · rw [Matrix.map_mul, hu₁, hv₁]
    calc u₁ * (v₁.map f₁ * u₂.map f₂).map s * ((v₂.map f₂ * u₁.map f₁).map s * v₁)
        = u₁ * ((v₁.map f₁ * u₂.map f₂).map s * (v₂.map f₂ * u₁.map f₁).map s) * v₁ := by
          simp only [Matrix.mul_assoc]
      _ = p.map j₁ := by rw [← Matrix.map_mul, e₄, hone, Matrix.mul_one, huv₁]
  · rw [Matrix.map_mul, hu₂, hv₂, huv₂]
  · rw [Matrix.map_mul, hu₁, hv₁, Matrix.map_one j₁ j₁.map_zero j₁.map_one]
    calc (v₂.map f₂ * u₁.map f₁).map s * v₁ * (u₁ * (v₁.map f₁ * u₂.map f₂).map s)
        = (v₂.map f₂ * u₁.map f₁).map s * (v₁ * u₁) * (v₁.map f₁ * u₂.map f₂).map s := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hvu₁, Matrix.mul_one, ← Matrix.map_mul, e₅, hone]
  · rw [Matrix.map_mul, hu₂, hv₂, hvu₂, Matrix.map_one j₂ j₂.map_zero j₂.map_one]

/-- For a pullback square with a ring section of `f₁`, a class in `K₀(A)` which vanishes in
`K₀(A₁)` and in `K₀(A₂)` is zero. -/
theorem KZero.eq_zero_of_split (sq : PullbackSquare j₁ j₂ f₁ f₂) (s : A₀ →+* A₁)
    (hs : ∀ a, f₁ (s a) = a) (x : KZero A) (h₁ : KZero.map j₁ x = 0) (h₂ : KZero.map j₂ x = 0) :
    x = 0 := by
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub x
  rw [map_sub, KZero.map_free, sub_eq_zero, KZero.map_cls] at h₁ h₂
  rw [KZero.free, KZero.cls_eq_cls_iff] at h₁
  obtain ⟨a, ha⟩ := h₁
  -- add the identity block needed over `A₁`, then compare over `A₂`
  have h₂' : KZero.cls (fromBlocks (p.map j₂) 0 0 (1 : Matrix (Fin a) (Fin a) A₂))
      (isIdempotentElem_fromBlocks (isIdempotentElem_map j₂ hp) .one) =
      KZero.cls (fromBlocks (1 : Matrix (Fin k) (Fin k) A₂) 0 0 (1 : Matrix (Fin a) (Fin a) A₂))
        (isIdempotentElem_fromBlocks .one .one) := by
    rw [KZero.cls_fromBlocks_one, KZero.cls_fromBlocks_one, h₂]
    rfl
  obtain ⟨b, hb⟩ := KZero.cls_eq_cls_iff.1 h₂'
  have key : IdemEquiv (fromBlocks (fromBlocks p 0 0 (1 : Matrix (Fin a) (Fin a) A)) 0 0
      (1 : Matrix (Fin b) (Fin b) A)) (1 : Matrix ((Fin k ⊕ Fin a) ⊕ Fin b) _ A) := by
    refine IdemEquiv.one_of_split sq s hs ?_ ?_
    · rw [map_fromBlocks_one, map_fromBlocks_one, ← fromBlocks_one, ← fromBlocks_one]
      exact ha.fromBlocks (.refl .one)
    · rw [map_fromBlocks_one, map_fromBlocks_one, ← fromBlocks_one, ← fromBlocks_one]
      exact hb
  rw [← fromBlocks_one, ← fromBlocks_one] at key
  have h := KZero.cls_eq_of_equiv (isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks hp .one)
    .one) (isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks .one .one) .one) key
  simp only [KZero.cls_fromBlocks_one] at h
  rw [KZero.free, sub_eq_zero]
  exact add_right_cancel (add_right_cancel h)

/-- For a pullback square with a ring section of `f₁`, a class in `K₋₁(A)` which vanishes in
`K₋₁(A₁)` and in `K₋₁(A₂)` is zero. The section is used three times: to make the two decompositions
compatible over `A₀`, to patch them over the polynomial rings, and to conclude that the remaining
class in `K₀(A[z, z⁻¹])` vanishes. -/
theorem KNegOne.eq_zero_of_split (sq : PullbackSquare j₁ j₂ f₁ f₂) (s : A₀ →+* A₁)
    (hs : ∀ a, f₁ (s a) = a) (x : KNegOne A) (h₁ : KNegOne.map j₁ x = 0)
    (h₂ : KNegOne.map j₂ x = 0) : x = 0 := by
  have hsec (y : A₀[X]) : polyMap f₁ (polyMap s y) = y := by ext n; simp [hs]
  have hsK (y : KZero A₀[X]) : KZero.map (polyMap f₁) (KZero.map (polyMap s) y) = y :=
    (KZero.map_map_of_eq (k := RingHom.id _) hsec y).trans (KZero.map_id y)
  have hF : Factors (polyMap f₁) (polyMap f₂) := .of_surjective fun y ↦ ⟨_, hsec y⟩
  obtain ⟨ξ, rfl⟩ := KNegOne.mk_surjective x
  rw [KNegOne.map_mk, KNegOne.mk_eq_zero_iff, mem_extendedClasses] at h₁ h₂
  obtain ⟨a₁, b₁, h₁⟩ := h₁
  obtain ⟨a₂, b₂, h₂⟩ := h₂
  -- the difference of the two decompositions over `A₀` is a relation
  let da := KZero.map (polyMap f₂) a₂ - KZero.map (polyMap f₁) a₁
  let db := KZero.map (polyMap f₂) b₂ - KZero.map (polyMap f₁) b₁
  have hd : KZero.map (posInclusion A₀) da + KZero.map (negInclusion A₀) db = 0 := by
    have e := KZero.map_map_comm sq.laurent.comm ξ
    simp only [← h₁, ← h₂, map_add, map_laurentMap_posInclusion, map_laurentMap_negInclusion] at e
    simp only [da, db, map_sub]
    rw [sub_add_sub_comm, e, sub_self]
  obtain ⟨a, ha₁, ha₂⟩ := KZero.exists_of_factors sq.poly hF (a₁ + KZero.map (polyMap s) da) a₂
    (by rw [map_add, hsK]; exact add_sub_cancel _ _)
  obtain ⟨b, hb₁, hb₂⟩ := KZero.exists_of_factors sq.poly hF (b₁ + KZero.map (polyMap s) db) b₂
    (by rw [map_add, hsK]; exact add_sub_cancel _ _)
  rw [KNegOne.mk_eq_zero_iff, mem_extendedClasses]
  refine ⟨a, b, sub_eq_zero.1 ?_⟩
  refine KZero.eq_zero_of_split sq.laurent (laurentMap s) (fun y ↦ by ext n; simp [hs]) _ ?_ ?_
  · rw [map_sub, map_add, map_laurentMap_posInclusion, map_laurentMap_negInclusion, ha₁, hb₁,
      map_add, map_add, ← map_laurentMap_posInclusion s, ← map_laurentMap_negInclusion s,
      add_add_add_comm, ← map_add, hd, map_zero, add_zero, h₁, sub_self]
  · rw [map_sub, map_add, map_laurentMap_posInclusion, map_laurentMap_negInclusion, ha₂, hb₂, h₂,
      sub_self]

end BanachK
