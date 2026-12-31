module

public import EndpointMatrices.KTheory
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Unitization

/-!
# `K₀` of the ideal of functions which are flat at the endpoints

The kernel `I` of the Taylor map `R → Q` consists of the functions which vanish with all their
derivatives at every endpoint (`mem_flatIdeal_iff`). This file proves the second part of
Corollary 5.5: the group `K_{ℂ,0}(I)`, that is, the kernel of `K₀(ℂ ⊕ I) → K₀(ℂ)`, vanishes.

A matrix over the unitization `ℂ ⊕ I` is the same as a complex matrix `A` and a matrix `P` over `R`
whose Taylor series are the constant ones with the value `A`. So `P` and the constant matrix `A`
have the same image `e` over `Q`. If the pair is idempotent, then `e` is an isomorphism between them
over `Q`, namely the identity of the image of `e`. By Proposition 5.4 it lifts to an isomorphism
over `R`, and the lift comes from `ℂ ⊕ I` because its Taylor series are the constant ones with the
same value `A` at every endpoint. Hence every idempotent matrix over `ℂ ⊕ I` is equivalent to a
complex matrix. The paper uses excision for H-unital algebras instead.
-/

@[expose] public section

open Set PowerSeries BanachK
open scoped Nat

namespace EndpointMatrices

universe u

variable {ι : Type*} {a b : ι → ℝ}

/-- The ideal of functions which are flat at every endpoint, that is, the kernel of the Taylor map,
as a complex algebra without unit. -/
def flatIdeal (h : ∀ i, a i < b i) : NonUnitalSubalgebra ℂ (SmoothRing a b) where
  carrier := {f | endpointTaylor h f = 0}
  add_mem' hf hg := (map_add _ _ _).trans (by rw [hf, hg, add_zero])
  zero_mem' := map_zero _
  mul_mem' hf hg := (map_mul _ _ _).trans (by rw [hf, hg, mul_zero])
  smul_mem' c f hf := by
    rw [mem_ofPred_eq, Algebra.smul_def, map_mul, hf, mul_zero]

/-- A function belongs to the flat ideal if and only if it and all its derivatives vanish at every
endpoint. -/
theorem mem_flatIdeal_iff (h : ∀ i, a i < b i) {f : SmoothRing a b} :
    f ∈ flatIdeal h ↔ ∀ i k,
      iteratedDerivWithin k (IccExtend (h i).le (f i).1) (Icc (a i) (b i)) (a i) = 0 ∧
        iteratedDerivWithin k (IccExtend (h i).le (f i).1) (Icc (a i) (b i)) (b i) = 0 := by
  have hk (i : ι) (x : Icc (a i) (b i)) (k : ℕ) : coeff k (taylor (h i) x (f i)) = 0 ↔
      iteratedDerivWithin k (IccExtend (h i).le (f i).1) (Icc (a i) (b i)) x = 0 := by
    rw [coeff_taylor_def, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  change endpointTaylor h f = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Prod.ext_iff, PowerSeries.ext_iff, PowerSeries.ext_iff, ← forall_and]
  exact forall_congr' fun k ↦ and_congr (hk i _ k) (hk i _ k)

/-- For a complex algebra `D`, possibly without unit, the group `K_{ℂ,0}(D)`: the kernel of the map
`K₀(ℂ ⊕ D) → K₀(ℂ)` which is induced by the augmentation of the unitization. -/
noncomputable def scalarRelKZero (D : Type u) [NonUnitalRing D] [Module ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] : AddSubgroup (KZero (Unitization ℂ D)) :=
  (KZero.map (Unitization.fstHom ℂ D).toRingHom).ker

/-- The Taylor series of a constant function is constant. -/
theorem taylor_algebraMap {a b : ℝ} (h : a < b) (x : Icc a b) (c : ℂ) :
    taylor h x (algebraMap ℂ (smoothExt a b) c) = C c := by
  ext k
  rw [coeff_taylor h x _ (contDiffAt_const (c := c)) fun _ ↦ rfl, iteratedDeriv_const, coeff_C]
  split_ifs with hk <;> simp [hk]

theorem endpointTaylor_algebraMap (h : ∀ i, a i < b i) (c : ℂ) :
    endpointTaylor h (algebraMap ℂ (SmoothRing a b) c) = algebraMap ℂ (EndpointRing ι) c :=
  funext fun i ↦ Prod.ext (taylor_algebraMap (h i) _ c) (taylor_algebraMap (h i) _ c)

namespace flatIdeal

/-- The augmentation `ℂ ⊕ I → ℂ`, `(c, f) ↦ c`, for the flat ideal `I` of `R`. -/
abbrev augmentation (h : ∀ i, a i < b i) : Unitization ℂ (flatIdeal h) →+* ℂ :=
  (Unitization.fstHom ℂ (flatIdeal h)).toRingHom

/-- The homomorphism `ℂ ⊕ I → R`, `(c, f) ↦ c + f`, for the flat ideal `I` of `R`. -/
noncomputable def toSmoothRing (h : ∀ i, a i < b i) :
    Unitization ℂ (flatIdeal h) →+* SmoothRing a b :=
  (Unitization.lift (NonUnitalSubalgebraClass.subtype (flatIdeal h))).toRingHom

theorem toSmoothRing_apply (h : ∀ i, a i < b i) (x : Unitization ℂ (flatIdeal h)) :
    toSmoothRing h x = algebraMap ℂ (SmoothRing a b) x.fst + x.snd := rfl

/-- The Taylor series of the image in `R` of an element of `ℂ ⊕ I` are constant and given by the
augmentation. -/
theorem endpointTaylor_toSmoothRing (h : ∀ i, a i < b i) (x : Unitization ℂ (flatIdeal h)) :
    endpointTaylor h (toSmoothRing h x) = algebraMap ℂ (EndpointRing ι) x.fst := by
  have hx : endpointTaylor h x.snd = 0 := x.snd.2
  rw [toSmoothRing_apply, map_add, endpointTaylor_algebraMap, hx, add_zero]

/-- A matrix over `ℂ ⊕ I` is determined by its augmentation and by its image over `R`. -/
theorem matrix_ext (h : ∀ i, a i < b i) {m n : Type*}
    {M N : Matrix m n (Unitization ℂ (flatIdeal h))}
    (h₁ : M.map (augmentation h) = N.map (augmentation h))
    (h₂ : M.map (toSmoothRing h) = N.map (toSmoothRing h)) : M = N := by
  ext1 i j
  have h₁ : (M i j).fst = (N i j).fst := congrFun (congrFun h₁ i) j
  have h₂ : toSmoothRing h (M i j) = toSmoothRing h (N i j) := congrFun (congrFun h₂ i) j
  rw [toSmoothRing_apply, toSmoothRing_apply, h₁] at h₂
  exact Unitization.ext h₁ (Subtype.ext (add_left_cancel h₂))

/-- A matrix over `R` whose Taylor series are constant with the value `A` comes from a matrix over
`ℂ ⊕ I` with the augmentation `A`. -/
theorem exists_matrix_map_eq (h : ∀ i, a i < b i) {m n : Type*} {A : Matrix m n ℂ}
    {P : Matrix m n (SmoothRing a b)}
    (hP : P.map (endpointTaylor h) = A.map (algebraMap ℂ (EndpointRing ι))) :
    ∃ M : Matrix m n (Unitization ℂ (flatIdeal h)),
      M.map (augmentation h) = A ∧ M.map (toSmoothRing h) = P := by
  have hmem (i : m) (j : n) :
      endpointTaylor h (P i j - algebraMap ℂ (SmoothRing a b) (A i j)) = 0 := by
    rw [map_sub, endpointTaylor_algebraMap, sub_eq_zero]
    exact congrFun (congrFun hP i) j
  exact ⟨.of fun i j ↦ .mk (A i j, ⟨_, hmem i j⟩), rfl,
    Matrix.ext fun i j ↦ add_sub_cancel (algebraMap ℂ (SmoothRing a b) (A i j)) (P i j)⟩

/-- An idempotent matrix over `ℂ ⊕ I` is equivalent to the complex matrix which is its
augmentation. -/
theorem idemEquiv_map_augmentation (h : ∀ i, a i < b i) {n : ℕ}
    {p : Matrix (Fin n) (Fin n) (Unitization ℂ (flatIdeal h))} (hp : IsIdempotentElem p) :
    IdemEquiv p
      ((p.map (augmentation h)).map (algebraMap ℂ (Unitization ℂ (flatIdeal h)))) := by
  set A := p.map (augmentation h)
  have hAA : A * A = A := (hp.map (augmentation h).mapMatrix).eq
  let e : Matrix (Fin n) (Fin n) (EndpointRing ι) := A.map (algebraMap ℂ (EndpointRing ι))
  have he : e * e = e := by rw [← Matrix.map_mul, hAA]
  have h₀ : (A.map (algebraMap ℂ (SmoothRing a b))).map (endpointTaylor h) = e :=
    Matrix.ext fun i j ↦ endpointTaylor_algebraMap h (A i j)
  have h₁ : (p.map (toSmoothRing h)).map (endpointTaylor h) = e :=
    Matrix.ext fun i j ↦ endpointTaylor_toSmoothRing h (p i j)
  -- the identity of the image of `e` lifts to an isomorphism between `A` and `p` over `R`
  obtain ⟨u, v, -, -, hvu, huv, hu, hv⟩ := exists_rectangular_lift h
    (p := A.map (algebraMap ℂ (SmoothRing a b))) (q := p.map (toSmoothRing h))
    (.map hAA (algebraMap ℂ (SmoothRing a b)).mapMatrix) (hp.map (toSmoothRing h).mapMatrix)
    (u' := e) (v' := e) (by rw [h₀, h₁, he, he]) (by rw [h₀, h₁, he, he]) (by rw [h₀, he])
    (by rw [h₁, he])
  obtain ⟨U, hU₁, hU₂⟩ := exists_matrix_map_eq h hu
  obtain ⟨V, hV₁, hV₂⟩ := exists_matrix_map_eq h hv
  refine ⟨U, V, matrix_ext h ?_ ?_, matrix_ext h ?_ ?_⟩
  · rw [Matrix.map_mul, hU₁, hV₁, hAA]
  · rw [Matrix.map_mul, hU₂, hV₂, huv]
  · rw [Matrix.map_mul, hU₁, hV₁, hAA]
    rfl
  · rw [Matrix.map_mul, hU₂, hV₂, hvu]
    ext1 i j
    exact ((toSmoothRing_apply h _).trans (add_zero _)).symm

/-- Every class in `K₀(ℂ ⊕ I)` comes from its image in `K₀(ℂ)`. -/
theorem kZero_map_algebraMap_map_augmentation (h : ∀ i, a i < b i)
    (c : KZero (Unitization ℂ (flatIdeal h))) :
    KZero.map (algebraMap ℂ (Unitization ℂ (flatIdeal h))) (KZero.map (augmentation h) c) = c := by
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub c
  rw [map_sub, map_sub, KZero.map_free, KZero.map_free, KZero.map_cls, KZero.map_cls]
  exact congrArg (· - _) (KZero.cls_eq_of_equiv _ _ (idemEquiv_map_augmentation h hp).symm)

end flatIdeal

/-- The second part of **Corollary 5.5**: `K_{ℂ,0}` of the flat ideal vanishes. -/
theorem scalarRelKZero_flatIdeal (h : ∀ i, a i < b i) : scalarRelKZero (flatIdeal h) = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun c hc ↦ ?_
  have hc : KZero.map (flatIdeal.augmentation h) c = 0 := hc
  rw [← flatIdeal.kZero_map_algebraMap_map_augmentation h c, hc, map_zero]

end EndpointMatrices
