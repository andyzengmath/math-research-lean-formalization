module

public import BanachK.KNegOne
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# `K₋₁` commutes with filtered colimits of rings

`AlgColimit A f g` says, in terms of elements, that the ring `B` is the colimit of a filtered system
of rings `A i`: every element of `B` comes from some stage, and an element which vanishes in `B`
vanishes at a later stage. Matrix rings, polynomial rings and Laurent polynomial rings inherit this
property. A finite set of matrix equations is therefore visible at some stage, so `K₀` commutes with
filtered colimits, and `K₋₁` does as well by its definition.

The categorical form is that the functor `kNegOneRing` from rings to abelian groups preserves
filtered colimits. This is the second part of Lemma B.6.
-/

@[expose] public section

namespace BanachK

open Matrix CategoryTheory Limits Polynomial LaurentPolynomial

universe v w u

/-- The ring `B` is the colimit of the filtered system of rings `A i`, in terms of elements. The
structure does not require that `J` is filtered or that identity morphisms act as identities.
Results which need the former assume `[IsFiltered J]`, and no result needs the latter. -/
structure AlgColimit {J : Type w} [Category.{v} J] (A : J → Type u) [∀ i, Ring (A i)]
    {B : Type*} [Ring B] (f : ∀ ⦃i j : J⦄, (i ⟶ j) → A i →+* A j) (g : ∀ i, A i →+* B) :
    Prop where
  /-- The transition maps preserve composition. -/
  map_map : ∀ ⦃i j k : J⦄ (φ : i ⟶ j) (ψ : j ⟶ k) (x : A i), f ψ (f φ x) = f (φ ≫ ψ) x
  /-- The maps to `B` are compatible with the transition maps. -/
  to_map : ∀ ⦃i j : J⦄ (φ : i ⟶ j) (x : A i), g j (f φ x) = g i x
  /-- Every element comes from some stage. -/
  exists_eq : ∀ b : B, ∃ (i : J) (x : A i), g i x = b
  /-- An element which vanishes in `B` vanishes at a later stage. -/
  exists_map_eq_zero : ∀ {i : J} (x : A i), g i x = 0 → ∃ (j : J) (φ : i ⟶ j), f φ x = 0

namespace AlgColimit

variable {J : Type w} [Category.{v} J] [IsFiltered J] {A : J → Type u} [∀ i, Ring (A i)]
  {B : Type*} [Ring B] {f : ∀ ⦃i j : J⦄, (i ⟶ j) → A i →+* A j} {g : ∀ i, A i →+* B}

section Families

variable {ι : Type*} [Finite ι]

/-- Finitely many elements of `B` come from one stage after a given one. -/
theorem exists_eq_family (h : AlgColimit A f g) (i₀ : J) (b : ι → B) :
    ∃ (i : J) (_ : i₀ ⟶ i) (x : ι → A i), ∀ k, g i (x k) = b k := by
  classical
  choose i x hx using fun k ↦ h.exists_eq (b k)
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (insert i₀ (Set.finite_range i).toFinset)
  have φ (k : ι) : i k ⟶ j := (hj (by simp)).some
  exact ⟨j, (hj (by simp)).some, fun k ↦ f (φ k) (x k), fun k ↦ by rw [h.to_map, hx]⟩

/-- Finitely many equations in `B` hold at one later stage. -/
theorem exists_map_eq_family (h : AlgColimit A f g) {i : J} (x y : ι → A i)
    (hx : ∀ k, g i (x k) = g i (y k)) : ∃ (j : J) (φ : i ⟶ j), ∀ k, f φ (x k) = f φ (y k) := by
  choose j φ hφ using fun k ↦ h.exists_map_eq_zero (x k - y k) (by rw [map_sub, hx, sub_self])
  obtain ⟨l, ψ, χ, hχ⟩ := IsFiltered.wideSpan φ
  refine ⟨l, ψ, fun k ↦ sub_eq_zero.1 ?_⟩
  rw [← map_sub, ← hχ k, ← h.map_map, hφ, map_zero]

end Families

section Matrices

variable {m n : Type*} [Finite m] [Finite n]

/-- A matrix over `B` comes from some stage after a given one. -/
theorem exists_matrix_eq (h : AlgColimit A f g) (i₀ : J) (M : Matrix m n B) :
    ∃ (i : J) (_ : i₀ ⟶ i) (N : Matrix m n (A i)), N.map (g i) = M := by
  obtain ⟨i, φ, x, hx⟩ := h.exists_eq_family i₀ fun k : m × n ↦ M k.1 k.2
  exact ⟨i, φ, Matrix.of fun a b ↦ x (a, b), by ext a b; exact hx (a, b)⟩

/-- An equation between matrices over `B` holds at a later stage. -/
theorem exists_matrix_map_eq (h : AlgColimit A f g) {i : J} {M N : Matrix m n (A i)}
    (hMN : M.map (g i) = N.map (g i)) :
    ∃ (j : J) (φ : i ⟶ j), M.map (f φ) = N.map (f φ) := by
  obtain ⟨j, φ, hφ⟩ := h.exists_map_eq_family (fun k : m × n ↦ M k.1 k.2) (fun k ↦ N k.1 k.2)
    fun k ↦ congrFun (congrFun hMN k.1) k.2
  exact ⟨j, φ, by ext a b; exact hφ (a, b)⟩

omit [IsFiltered J] [Finite m] [Finite n] in
theorem matrix_map_map (h : AlgColimit A f g) {i j k : J} (φ : i ⟶ j) (ψ : j ⟶ k)
    (M : Matrix m n (A i)) : (M.map (f φ)).map (f ψ) = M.map (f (φ ≫ ψ)) := by
  ext a b; exact h.map_map φ ψ (M a b)

omit [IsFiltered J] [Finite m] [Finite n] in
theorem matrix_to_map (h : AlgColimit A f g) {i j : J} (φ : i ⟶ j) (M : Matrix m n (A i)) :
    (M.map (f φ)).map (g j) = M.map (g i) := by
  ext a b; exact h.to_map φ (M a b)

end Matrices

section Polynomials

/-- Monoid rings over a filtered colimit form a filtered colimit. -/
theorem addMonoidAlgebra (M : Type*) [AddMonoid M] (h : AlgColimit A f g) :
    AlgColimit (fun i ↦ AddMonoidAlgebra (A i) M)
      (fun _ _ φ ↦ AddMonoidAlgebra.mapRingHom M (f φ))
      (fun i ↦ AddMonoidAlgebra.mapRingHom M (g i)) where
  map_map _ _ _ φ ψ x := by ext n; simp [h.map_map]
  to_map _ _ φ x := by ext n; simp [h.to_map]
  exists_eq b := by
    obtain ⟨i, -, x, hx⟩ := h.exists_eq_family IsFiltered.nonempty.some
      (fun n : b.coeff.support ↦ b.coeff n)
    refine ⟨i, ∑ n : b.coeff.support, .single n.val (x n), ?_⟩
    simp only [map_sum, AddMonoidAlgebra.mapRingHom_single, hx]
    exact (Finset.sum_coe_sort _ fun n ↦ AddMonoidAlgebra.single n (b.coeff n)).trans
      (AddMonoidAlgebra.sum_coeff_single b)
  exists_map_eq_zero {i} x hx := by
    obtain ⟨j, φ, hφ⟩ := h.exists_map_eq_family (fun n : x.coeff.support ↦ x.coeff n) 0 fun n ↦ by
      simpa using congr(($hx).coeff n)
    refine ⟨j, φ, ?_⟩
    ext n
    by_cases hn : n ∈ x.coeff.support
    · simpa using hφ ⟨n, hn⟩
    · simp [Finsupp.notMem_support_iff.1 hn]

/-- Laurent polynomial rings over a filtered colimit form a filtered colimit. -/
theorem laurent (h : AlgColimit A f g) :
    AlgColimit (fun i ↦ (A i)[T;T⁻¹]) (fun _ _ φ ↦ laurentMap (f φ)) (fun i ↦ laurentMap (g i)) :=
  h.addMonoidAlgebra ℤ

/-- Polynomial rings over a filtered colimit form a filtered colimit. -/
theorem poly (h : AlgColimit A f g) :
    AlgColimit (fun i ↦ (A i)[X]) (fun _ _ φ ↦ polyMap (f φ)) (fun i ↦ polyMap (g i)) :=
  h.addMonoidAlgebra ℕ

end Polynomials

section KTheory

/-- Idempotents at one stage which become equivalent over `B` become equivalent at a later
stage. -/
theorem exists_idemEquiv (h : AlgColimit A f g) {i : J} {m n : Type*} [Fintype m] [Fintype n]
    {p : Matrix m m (A i)} {q : Matrix n n (A i)}
    (he : IdemEquiv (p.map (g i)) (q.map (g i))) :
    ∃ (j : J) (φ : i ⟶ j), IdemEquiv (p.map (f φ)) (q.map (f φ)) := by
  obtain ⟨u, v, huv, hvu⟩ := he
  obtain ⟨j₁, φ₁, u₁, hu₁⟩ := h.exists_matrix_eq i u
  obtain ⟨j₂, φ₂, v₂, hv₂⟩ := h.exists_matrix_eq j₁ v
  obtain ⟨j₃, φ₃, h₃⟩ := h.exists_matrix_map_eq (M := u₁.map (f φ₂) * v₂)
    (N := p.map (f (φ₁ ≫ φ₂))) (by
      rw [Matrix.map_mul, h.matrix_to_map, h.matrix_to_map, hu₁, hv₂, huv])
  obtain ⟨j₄, φ₄, h₄⟩ := h.exists_matrix_map_eq
    (M := v₂.map (f φ₃) * (u₁.map (f φ₂)).map (f φ₃)) (N := q.map (f ((φ₁ ≫ φ₂) ≫ φ₃))) (by
      rw [Matrix.map_mul, h.matrix_to_map, h.matrix_to_map, h.matrix_to_map, h.matrix_to_map,
        hu₁, hv₂, hvu])
  refine ⟨j₄, ((φ₁ ≫ φ₂) ≫ φ₃) ≫ φ₄, ((u₁.map (f φ₂)).map (f φ₃)).map (f φ₄),
    (v₂.map (f φ₃)).map (f φ₄), ?_, ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h₃, h.matrix_map_map, h.matrix_map_map,
      Category.assoc (φ₁ ≫ φ₂)]
  · rw [← Matrix.map_mul, h₄, h.matrix_map_map]

/-- `K₀` commutes with filtered colimits, surjectivity. -/
theorem exists_kZero_map_eq (h : AlgColimit A f g) (y : KZero B) :
    ∃ (i : J) (x : KZero (A i)), KZero.map (g i) x = y := by
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub y
  obtain ⟨i, -, q, hq⟩ := h.exists_matrix_eq IsFiltered.nonempty.some p
  obtain ⟨j, φ, hφ⟩ := h.exists_matrix_map_eq (M := q * q) (N := q) (by
    rw [Matrix.map_mul, hq, hp.eq])
  have hq' : IsIdempotentElem (q.map (f φ)) := by
    rw [Matrix.map_mul] at hφ; exact hφ
  refine ⟨j, KZero.cls (q.map (f φ)) hq' - KZero.free _ k, ?_⟩
  rw [map_sub, KZero.map_free, KZero.map_cls]
  congr 1
  refine KZero.cls_eq_of_equiv _ _ ?_
  rw [h.matrix_to_map, hq]
  exact .refl hp

/-- `K₀` commutes with filtered colimits, injectivity. -/
theorem exists_kZero_map_eq_zero (h : AlgColimit A f g) {i : J} (x : KZero (A i))
    (hx : KZero.map (g i) x = 0) : ∃ (j : J) (φ : i ⟶ j), KZero.map (f φ) x = 0 := by
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub x
  obtain ⟨a, ha⟩ := (KZero.map_cls_sub_free_eq_zero_iff _ hp k).1 hx
  obtain ⟨j, φ, hφ⟩ := h.exists_idemEquiv ha
  exact ⟨j, φ, (KZero.map_cls_sub_free_eq_zero_iff _ hp k).2 ⟨a, hφ⟩⟩

/-- `K₋₁` commutes with filtered colimits, surjectivity. -/
theorem exists_kNegOne_map_eq (h : AlgColimit A f g) (y : KNegOne B) :
    ∃ (i : J) (x : KNegOne (A i)), KNegOne.map (g i) x = y := by
  obtain ⟨y, rfl⟩ := KNegOne.mk_surjective y
  obtain ⟨i, x, rfl⟩ := h.laurent.exists_kZero_map_eq y
  exact ⟨i, .mk x, KNegOne.map_mk _ _⟩

/-- `K₋₁` commutes with filtered colimits, injectivity. -/
theorem exists_kNegOne_map_eq_zero (h : AlgColimit A f g) {i : J} (x : KNegOne (A i))
    (hx : KNegOne.map (g i) x = 0) : ∃ (j : J) (φ : i ⟶ j), KNegOne.map (f φ) x = 0 := by
  obtain ⟨x, rfl⟩ := KNegOne.mk_surjective x
  rw [KNegOne.map_mk, KNegOne.mk_eq_zero_iff, mem_extendedClasses] at hx
  obtain ⟨yp, ym, hy⟩ := hx
  obtain ⟨j₁, wp, rfl⟩ := h.poly.exists_kZero_map_eq yp
  obtain ⟨j₂, wm, rfl⟩ := h.poly.exists_kZero_map_eq ym
  -- move everything to a common stage
  let k := IsFiltered.max₃ i j₁ j₂
  let φ : i ⟶ k := IsFiltered.firstToMax₃ i j₁ j₂
  let wp' := KZero.map (polyMap (f (IsFiltered.secondToMax₃ i j₁ j₂))) wp
  let wm' := KZero.map (polyMap (f (IsFiltered.thirdToMax₃ i j₁ j₂))) wm
  -- the difference between `x` and the two extended classes vanishes at a later stage
  obtain ⟨l, ψ, hψ⟩ := h.laurent.exists_kZero_map_eq_zero (i := k)
    (KZero.map (laurentMap (f φ)) x -
      (KZero.map (posInclusion (A k)) wp' + KZero.map (negInclusion (A k)) wm')) (by
      rw [map_sub, map_add, map_laurentMap_posInclusion, map_laurentMap_negInclusion,
        map_laurentMap_laurentMap (h.to_map φ), KZero.map_map_of_eq (h.poly.to_map _),
        KZero.map_map_of_eq (h.poly.to_map _), hy, sub_self])
  refine ⟨l, φ ≫ ψ, ?_⟩
  rw [KNegOne.map_mk, KNegOne.mk_eq_zero_iff, mem_extendedClasses]
  refine ⟨KZero.map (polyMap (f ψ)) wp', KZero.map (polyMap (f ψ)) wm', ?_⟩
  rw [map_sub, map_add, map_laurentMap_posInclusion, map_laurentMap_negInclusion,
    map_laurentMap_laurentMap (h.map_map φ ψ), sub_eq_zero] at hψ
  exact hψ.symm

end KTheory

end AlgColimit

/-- `K₋₁` as a functor from rings to abelian groups. -/
noncomputable def kNegOneRing : RingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := .of (KNegOne R)
  map φ := AddCommGrpCat.ofHom (KNegOne.map φ.hom)
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ KNegOne.map_id x)
  map_comp φ ψ := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun x ↦ (KNegOne.map_map ψ.hom φ.hom x).symm)

/-- A filtered colimit in the category of rings satisfies `AlgColimit`. -/
theorem algColimit_of_isColimit {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ RingCat.{u}}
    {c : Cocone F} (hc : IsColimit c) :
    AlgColimit (B := c.pt) (fun i ↦ F.obj i) (fun _ _ φ ↦ (F.map φ).hom)
      (fun i ↦ (c.ι.app i).hom) where
  map_map _ _ _ φ ψ x := by rw [F.map_comp]; rfl
  to_map _ _ φ x := c.w_apply φ x
  exists_eq b := Concrete.isColimit_exists_rep F hc b
  exists_map_eq_zero {i} x hx := by
    obtain ⟨j, φ, hφ⟩ := (hc.eq_iff' x 0).1 (by
      rw [map_zero]; exact hx)
    exact ⟨j, φ, hφ.trans (map_zero _)⟩

/-- **`K₋₁` commutes with filtered colimits of rings.** -/
instance : PreservesFilteredColimits kNegOneRing.{u} where
  preserves_filtered_colimits J _ _ :=
    { preservesColimit := fun {F} ↦
        { preserves := fun {c} hc ↦ ⟨by
            have h := algColimit_of_isColimit hc
            have := reflectsColimit_of_reflectsIsomorphisms (F ⋙ kNegOneRing.{u})
              (forget AddCommGrpCat.{u})
            refine isColimitOfReflects (forget AddCommGrpCat.{u}) ?_
            refine Types.FilteredColimit.isColimitOf' _ _ (fun y ↦ ?_) (fun i x y hxy ↦ ?_)
            · obtain ⟨i, x, hx⟩ := h.exists_kNegOne_map_eq y
              exact ⟨i, x, hx.symm⟩
            · let x' : KNegOne (F.obj i) := x
              let y' : KNegOne (F.obj i) := y
              obtain ⟨j, φ, hφ⟩ := h.exists_kNegOne_map_eq_zero (x' - y') (by
                rw [map_sub, sub_eq_zero]; exact hxy)
              rw [map_sub, sub_eq_zero] at hφ
              exact ⟨j, φ, hφ⟩⟩ } }

/-- The category of rings has filtered colimits, also when the index category lies in a smaller
universe than the rings. -/
instance {J : Type v} [SmallCategory J] [IsFiltered J] :
    HasColimitsOfShape J RingCat.{max v u} where
  has_colimit F := ⟨⟨⟨RingCat.FilteredColimits.colimitCocone F,
    RingCat.FilteredColimits.colimitCoconeIsColimit F⟩⟩⟩

end BanachK
