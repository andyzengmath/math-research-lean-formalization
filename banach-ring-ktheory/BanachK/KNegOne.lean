module

public import BanachK.KZero
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Bass's group `K₋₁`

`KNegOne R` is the cokernel of `K₀(R[z]) ⊕ K₀(R[z⁻¹]) → K₀(R[z, z⁻¹])`, Bass's definition of
`K₋₁(R)` for a possibly noncommutative unital ring. The variable `z` is central.
-/

@[expose] public section

namespace BanachK

open Polynomial LaurentPolynomial

universe u v w

variable (R : Type u) [Ring R] {S : Type v} [Ring S] {T' : Type w} [Ring T']

/-- The inclusion `R[z] → R[z, z⁻¹]`. -/
noncomputable def posInclusion : R[X] →+* R[T;T⁻¹] := Polynomial.toLaurent

/-- The substitution `z ↦ z⁻¹` on Laurent polynomials. -/
noncomputable def invertVariable : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom R (-AddMonoidHom.id ℤ)

/-- The map `R[z] → R[z, z⁻¹]` sending the variable to `z⁻¹`. Its image is `R[z⁻¹]`. -/
noncomputable def negInclusion : R[X] →+* R[T;T⁻¹] := (invertVariable R).comp (posInclusion R)

variable {R}

theorem coeff_posInclusion_natCast (p : R[X]) (n : ℕ) :
    (posInclusion R p).coeff (n : ℤ) = p.coeff n :=
  Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ _

theorem coeff_posInclusion_of_neg (p : R[X]) {n : ℤ} (hn : n < 0) :
    (posInclusion R p).coeff n = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨k, hk⟩
  have hk' : (k : ℤ) = n := hk
  omega

@[simp]
theorem coeff_invertVariable (f : R[T;T⁻¹]) (n : ℤ) :
    (invertVariable R f).coeff n = f.coeff (-n) :=
  Finsupp.mapDomain_equiv_apply (f := Equiv.neg ℤ) f.coeff n

theorem coeff_negInclusion (p : R[X]) (n : ℤ) :
    (negInclusion R p).coeff n = (posInclusion R p).coeff (-n) :=
  coeff_invertVariable _ _

@[simp]
theorem posInclusion_X : posInclusion R X = T 1 := Polynomial.toLaurent_X

@[simp]
theorem posInclusion_C (r : R) : posInclusion R (Polynomial.C r) = LaurentPolynomial.C r :=
  Polynomial.toLaurent_C r

@[simp]
theorem negInclusion_X : negInclusion R X = T (-1) := by
  rw [negInclusion, RingHom.comp_apply, posInclusion_X]
  exact AddMonoidAlgebra.mapDomain_single

@[simp]
theorem negInclusion_C (r : R) : negInclusion R (Polynomial.C r) = LaurentPolynomial.C r := by
  rw [negInclusion, RingHom.comp_apply, posInclusion_C]
  exact AddMonoidAlgebra.mapDomain_single

/-- A Laurent polynomial without negative powers of `z` comes from `R[z]`. -/
theorem exists_posInclusion_eq (f : R[T;T⁻¹]) (hf : ∀ n < 0, f.coeff n = 0) :
    ∃ p : R[X], posInclusion R p = f :=
  ⟨LaurentPolynomial.trunc f, AddMonoidAlgebra.mapDomain_comapDomain (fun n hn ↦
    ⟨n.toNat, Int.toNat_of_nonneg (not_lt.1 fun h ↦ Finsupp.mem_support_iff.1 hn (hf n h))⟩)
    Nat.cast_injective⟩

/-- A Laurent polynomial without positive powers of `z` comes from `R[z⁻¹]`. -/
theorem exists_negInclusion_eq (f : R[T;T⁻¹]) (hf : ∀ n > 0, f.coeff n = 0) :
    ∃ p : R[X], negInclusion R p = f := by
  obtain ⟨p, hp⟩ := exists_posInclusion_eq (invertVariable R f)
    (fun n hn ↦ by rw [coeff_invertVariable]; exact hf _ (by omega))
  refine ⟨p, ?_⟩
  ext n
  rw [coeff_negInclusion, hp, coeff_invertVariable, neg_neg]

theorem posInclusion_injective : Function.Injective (posInclusion R) :=
  Polynomial.toLaurent_injective

theorem negInclusion_injective : Function.Injective (negInclusion R) :=
  (AddMonoidAlgebra.mapDomain_injective neg_injective).comp posInclusion_injective

/-- The map of Laurent polynomial rings induced by a ring homomorphism on coefficients. -/
noncomputable def laurentMap (f : R →+* S) : R[T;T⁻¹] →+* S[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ f

/-- The map of polynomial rings induced by a ring homomorphism on coefficients. -/
noncomputable def polyMap (f : R →+* S) : R[X] →+* S[X] := AddMonoidAlgebra.mapRingHom ℕ f

@[simp]
theorem coeff_laurentMap (f : R →+* S) (x : R[T;T⁻¹]) (n : ℤ) :
    (laurentMap f x).coeff n = f (x.coeff n) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

@[simp]
theorem coeff_polyMap (f : R →+* S) (x : R[X]) (n : ℕ) :
    (polyMap f x).coeff n = f (x.coeff n) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem laurentMap_posInclusion (f : R →+* S) (p : R[X]) :
    laurentMap f (posInclusion R p) = posInclusion S (polyMap f p) :=
  DFunLike.congr_fun (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom f _) p

theorem laurentMap_negInclusion (f : R →+* S) (p : R[X]) :
    laurentMap f (negInclusion R p) = negInclusion S (polyMap f p) := by
  ext n
  rw [coeff_laurentMap, coeff_negInclusion, coeff_negInclusion, ← laurentMap_posInclusion,
    coeff_laurentMap]

theorem map_laurentMap_posInclusion (f : R →+* S) (y : KZero R[X]) :
    KZero.map (laurentMap f) (KZero.map (posInclusion R) y) =
      KZero.map (posInclusion S) (KZero.map (polyMap f) y) :=
  KZero.map_map_comm (laurentMap_posInclusion f) y

theorem map_laurentMap_negInclusion (f : R →+* S) (y : KZero R[X]) :
    KZero.map (laurentMap f) (KZero.map (negInclusion R) y) =
      KZero.map (negInclusion S) (KZero.map (polyMap f) y) :=
  KZero.map_map_comm (laurentMap_negInclusion f) y

/-- If `g (f a) = k a` for all `a`, then the same holds for the induced maps on
`K₀(R[z, z⁻¹])`. -/
theorem map_laurentMap_laurentMap {f : R →+* S} {g : S →+* T'} {k : R →+* T'}
    (h : ∀ a, g (f a) = k a) (x : KZero R[T;T⁻¹]) :
    KZero.map (laurentMap g) (KZero.map (laurentMap f) x) = KZero.map (laurentMap k) x :=
  KZero.map_map_of_eq (fun p ↦ by ext n; simp [h]) x

variable (R) in
/-- The subgroup of `K₀(R[z, z⁻¹])` generated by classes extended from `R[z]` and `R[z⁻¹]`. -/
noncomputable def extendedClasses : AddSubgroup (KZero R[T;T⁻¹]) :=
  (KZero.map (posInclusion R)).range ⊔ (KZero.map (negInclusion R)).range

theorem mem_extendedClasses {x : KZero R[T;T⁻¹]} : x ∈ extendedClasses R ↔
    ∃ y z : KZero R[X], KZero.map (posInclusion R) y + KZero.map (negInclusion R) z = x := by
  simp [extendedClasses, AddSubgroup.mem_sup]

theorem map_mem_extendedClasses (f : R →+* S) {x : KZero R[T;T⁻¹]} (hx : x ∈ extendedClasses R) :
    KZero.map (laurentMap f) x ∈ extendedClasses S := by
  obtain ⟨y, z, rfl⟩ := mem_extendedClasses.1 hx
  refine mem_extendedClasses.2 ⟨KZero.map (polyMap f) y, KZero.map (polyMap f) z, ?_⟩
  rw [map_add, map_laurentMap_posInclusion, map_laurentMap_negInclusion]

variable (R) in
/-- Bass's group `K₋₁(R)`, the cokernel of `K₀(R[z]) ⊕ K₀(R[z⁻¹]) → K₀(R[z, z⁻¹])`. -/
abbrev KNegOne : Type u := KZero R[T;T⁻¹] ⧸ extendedClasses R

namespace KNegOne

/-- The class in `K₋₁(R)` of an element of `K₀(R[z, z⁻¹])`. -/
noncomputable def mk : KZero R[T;T⁻¹] →+ KNegOne R := QuotientAddGroup.mk' _

theorem mk_surjective : Function.Surjective (mk (R := R)) := QuotientAddGroup.mk'_surjective _

theorem mk_eq_zero_iff {x : KZero R[T;T⁻¹]} : mk x = 0 ↔ x ∈ extendedClasses R :=
  QuotientAddGroup.eq_zero_iff x

/-- Functoriality of `K₋₁`. -/
noncomputable def map (f : R →+* S) : KNegOne R →+ KNegOne S :=
  QuotientAddGroup.map _ _ (KZero.map (laurentMap f)) fun _ hx ↦ map_mem_extendedClasses f hx

@[simp]
theorem map_mk (f : R →+* S) (x : KZero R[T;T⁻¹]) :
    map f (mk x) = mk (KZero.map (laurentMap f) x) := rfl

@[simp]
theorem map_id (x : KNegOne R) : map (RingHom.id R) x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [map_mk, laurentMap, AddMonoidAlgebra.mapRingHom_id, KZero.map_id]

theorem map_map (g : S →+* T') (f : R →+* S) (x : KNegOne R) :
    map g (map f x) = map (g.comp f) x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [map_mk, map_mk, map_mk, map_laurentMap_laurentMap (k := g.comp f) fun _ ↦ rfl]

end KNegOne

end BanachK
