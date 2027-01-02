module

public import Resolution.Quadratic.CircleBundle
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# The real K-theory of the circle

The isomorphism classes of real vector bundles over the circle form a commutative monoid with the
direct sum, and `KO⁰(S¹)` is its Grothendieck group. As in `CircleBundle.lean`, a bundle is given by
its holonomy, an invertible matrix. The holonomy of the direct sum is the block sum. The class in
this group of a vector bundle over the circle in the sense of Mathlib, and the proof that the group
is the Grothendieck group of these bundles, are contained in `CircleVectorBundle.lean`.

The rank is a homomorphism from `KO⁰(S¹)` to `ℤ`. The first Stiefel–Whitney class of a bundle is
defined as the sign of the determinant of the holonomy. It is multiplicative for direct sums, so it
is a homomorphism from `KO⁰(S¹)` to `ℤˣ = {1, -1}`. The classification of the bundles implies that
the two homomorphisms together are an isomorphism `KO⁰(S¹) ≅ ℤ × ℤ/2` (`koCircleEquiv`).
-/

@[expose] public section

noncomputable section

open scoped Matrix MatrixGroups

namespace Resolution

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### The monoid of isomorphism classes -/

/-- The block sum of two invertible matrices. It is the holonomy of the direct sum of the bundles
with these holonomies. -/
def blockSum (A : GL m ℝ) (B : GL n ℝ) : GL (m ⊕ n) ℝ where
  val := Matrix.fromBlocks A 0 0 B
  inv := Matrix.fromBlocks (A⁻¹ : GL m ℝ) 0 0 (B⁻¹ : GL n ℝ)
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

theorem detSign_blockSum (A : GL m ℝ) (B : GL n ℝ) :
    detSign (blockSum A B) = detSign A * detSign B := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_detSign, coe_detSign, coe_detSign, ← SignType.coe_mul, ← sign_mul]
  exact congrArg _ (congrArg _ (Matrix.det_fromBlocks_zero₂₁ _ _ _))

/-- A real vector bundle over the circle, given by its rank and its holonomy. -/
structure CircleVectorBundle where
  /-- The rank of the bundle. -/
  rank : ℕ
  /-- The holonomy of the bundle. -/
  holonomy : GL (Fin rank) ℝ

/-- The equivalence relation of isomorphism between bundles over the circle. -/
instance CircleVectorBundle.setoid : Setoid CircleVectorBundle where
  r E F := HolonomyIso (E.holonomy : Matrix (Fin E.rank) (Fin E.rank) ℝ)
    (F.holonomy : Matrix (Fin F.rank) (Fin F.rank) ℝ)
  iseqv := ⟨fun _ ↦ .refl _, .symm, .trans⟩

/-- The isomorphism classes of real vector bundles over the circle. -/
def CircleVectorBundleClass : Type := Quotient CircleVectorBundle.setoid

/-- The isomorphism class of the bundle with the holonomy `A`. The basis of the vector space `ℝʳ` on
which `A` acts may be indexed by any finite type. -/
def bundleClass (A : GL n ℝ) : CircleVectorBundleClass :=
  Quotient.mk _ ⟨Fintype.card n, Matrix.GeneralLinearGroup.reindex ℝ (Fintype.equivFin n) A⟩

theorem bundleClass_eq_iff {A : GL m ℝ} {B : GL n ℝ} :
    bundleClass A = bundleClass B ↔ HolonomyIso (A : Matrix m m ℝ) (B : Matrix n n ℝ) := by
  have i : HolonomyIso (Matrix.GeneralLinearGroup.reindex ℝ (Fintype.equivFin m) A).val A.val :=
    .submatrix _ _
  have j : HolonomyIso (Matrix.GeneralLinearGroup.reindex ℝ (Fintype.equivFin n) B).val B.val :=
    .submatrix _ _
  exact Quotient.eq.trans ⟨fun h ↦ i.symm.trans (h.trans j), fun h ↦ i.trans (h.trans j.symm)⟩

namespace CircleVectorBundleClass

/-- The rank of a bundle. -/
def rank : CircleVectorBundleClass → ℕ :=
  Quotient.lift CircleVectorBundle.rank fun _ _ i ↦ by simpa using HolonomyIso.card_eq i

/-- The first Stiefel–Whitney class of a bundle, the sign of the determinant of its holonomy. -/
def sign : CircleVectorBundleClass → ℤˣ :=
  Quotient.lift (fun E ↦ detSign E.holonomy) fun _ _ i ↦ HolonomyIso.detSign_eq i

theorem rank_bundleClass (A : GL n ℝ) : (bundleClass A).rank = Fintype.card n := rfl

theorem sign_bundleClass (A : GL n ℝ) : (bundleClass A).sign = detSign A :=
  (HolonomyIso.submatrix (A : Matrix n n ℝ) (Fintype.equivFin n).symm).detSign_eq

theorem exists_bundleClass (x : CircleVectorBundleClass) :
    ∃ (r : ℕ) (A : GL (Fin r) ℝ), bundleClass A = x := by
  induction x using Quotient.ind with | _ E =>
  have i : HolonomyIso
      (Matrix.GeneralLinearGroup.reindex ℝ (Fintype.equivFin (Fin E.rank)) E.holonomy).val
      E.holonomy.val := .submatrix _ _
  exact ⟨E.rank, E.holonomy, Quotient.sound i⟩

/-- The rank and the first Stiefel–Whitney class determine the isomorphism class of a bundle. -/
@[ext]
theorem ext {x y : CircleVectorBundleClass} (rank : x.rank = y.rank) (sign : x.sign = y.sign) :
    x = y := by
  obtain ⟨r, A, rfl⟩ := exists_bundleClass x
  obtain ⟨s, B, rfl⟩ := exists_bundleClass y
  rw [sign_bundleClass, sign_bundleClass] at sign
  exact bundleClass_eq_iff.mpr (holonomyIso_iff.mpr ⟨rank, sign⟩)

/-- The class of the bundle of rank zero. -/
instance : Zero CircleVectorBundleClass := ⟨bundleClass (1 : GL (Fin 0) ℝ)⟩

/-- The class of the direct sum of two bundles. -/
instance : Add CircleVectorBundleClass where
  add := Quotient.lift₂ (fun E F ↦ bundleClass (blockSum E.holonomy F.holonomy))
    fun E F E' F' i j ↦ bundleClass_eq_iff.mpr <| holonomyIso_iff.mpr
      ⟨by simpa using congrArg₂ (· + ·) (HolonomyIso.card_eq i) (HolonomyIso.card_eq j), by
        rw [detSign_blockSum, detSign_blockSum, HolonomyIso.detSign_eq i,
          HolonomyIso.detSign_eq j]⟩

theorem rank_zero : (0 : CircleVectorBundleClass).rank = 0 := rfl

theorem sign_zero : (0 : CircleVectorBundleClass).sign = 1 :=
  (sign_bundleClass (1 : GL (Fin 0) ℝ)).trans (map_one _)

theorem rank_add (x y : CircleVectorBundleClass) : (x + y).rank = x.rank + y.rank := by
  induction x using Quotient.ind with | _ E =>
  induction y using Quotient.ind with | _ F =>
  refine (rank_bundleClass (blockSum E.holonomy F.holonomy)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- The first Stiefel–Whitney class of a direct sum is the sum in `ℤ/2`, that is, the product in
`{1, -1}`. -/
theorem sign_add (x y : CircleVectorBundleClass) : (x + y).sign = x.sign * y.sign := by
  induction x using Quotient.ind with | _ E =>
  induction y using Quotient.ind with | _ F =>
  exact (sign_bundleClass (blockSum E.holonomy F.holonomy)).trans (detSign_blockSum _ _)

/-- The direct sum makes the isomorphism classes of bundles a commutative monoid. -/
instance : AddCommMonoid CircleVectorBundleClass where
  add_assoc x y z := by ext <;> simp [rank_add, sign_add, add_assoc, mul_assoc]
  zero_add x := by ext <;> simp [rank_add, sign_add, rank_zero, sign_zero]
  add_zero x := by ext <;> simp [rank_add, sign_add, rank_zero, sign_zero]
  add_comm x y := by ext <;> simp [rank_add, sign_add, add_comm, mul_comm]
  nsmul := nsmulRec

end CircleVectorBundleClass

open CircleVectorBundleClass

theorem bundleClass_blockSum (A : GL m ℝ) (B : GL n ℝ) :
    bundleClass (blockSum A B) = bundleClass A + bundleClass B := by
  ext
  · simp [rank_add, rank_bundleClass]
  · simp [sign_add, sign_bundleClass, detSign_blockSum]

/-! ### The Grothendieck group -/

/-- The real K-theory `KO⁰(S¹)` of the circle: the Grothendieck group of the commutative monoid of
the isomorphism classes of real vector bundles over the circle. -/
abbrev KOCircle : Type := Algebra.GrothendieckAddGroup CircleVectorBundleClass

/-- The class in `KO⁰(S¹)` of the bundle with the holonomy `A`. -/
def koClass (A : GL n ℝ) : KOCircle := Algebra.GrothendieckAddGroup.of (bundleClass A)

/-- The class of a direct sum is the sum of the classes. -/
theorem koClass_blockSum (A : GL m ℝ) (B : GL n ℝ) :
    koClass (blockSum A B) = koClass A + koClass B := by
  rw [koClass, bundleClass_blockSum, map_add]
  rfl

/-- The rank as a homomorphism from `KO⁰(S¹)` to `ℤ`. -/
def koRank : KOCircle →+ ℤ :=
  Algebra.GrothendieckAddGroup.lift
    { toFun := fun x ↦ x.rank
      map_zero' := by rw [rank_zero, Nat.cast_zero]
      map_add' := fun x y ↦ by rw [rank_add, Nat.cast_add] }

/-- The first Stiefel–Whitney class as a homomorphism from `KO⁰(S¹)` to the group
`H¹(S¹; ℤ/2) = {1, -1}`, which is written additively. It is defined as the sign of the determinant
of the holonomy, without cohomology. -/
def stiefelWhitney : KOCircle →+ Additive ℤˣ :=
  Algebra.GrothendieckAddGroup.lift
    { toFun := fun x ↦ .ofMul x.sign
      map_zero' := by rw [sign_zero, ofMul_one]
      map_add' := fun x y ↦ by rw [sign_add, ofMul_mul] }

/-- The rank of the class of a bundle is the rank of the bundle. -/
theorem koRank_koClass (A : GL n ℝ) : koRank (koClass A) = Fintype.card n :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) (bundleClass A)

/-- The first Stiefel–Whitney class of a bundle is the sign of the determinant of its holonomy. -/
theorem stiefelWhitney_koClass (A : GL n ℝ) :
    stiefelWhitney (koClass A) = .ofMul (detSign A) := by
  rw [← sign_bundleClass]
  exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) (bundleClass A)

/-- Two bundles have the same class in `KO⁰(S¹)` if and only if they are isomorphic. -/
theorem koClass_eq_iff {A : GL m ℝ} {B : GL n ℝ} :
    koClass A = koClass B ↔ HolonomyIso (A : Matrix m m ℝ) (B : Matrix n n ℝ) := by
  refine ⟨fun h ↦ holonomyIso_iff.mpr ⟨?_, ?_⟩, fun i ↦ congrArg _ (bundleClass_eq_iff.mpr i)⟩
  · have rank := congrArg koRank h
    rw [koRank_koClass, koRank_koClass] at rank
    exact_mod_cast rank
  · have sign := congrArg stiefelWhitney h
    rw [stiefelWhitney_koClass, stiefelWhitney_koClass] at sign
    exact Additive.ofMul.injective sign

/-- Every element of `KO⁰(S¹)` is a virtual bundle, the difference of the classes of two bundles. -/
theorem exists_koClass_sub (x : KOCircle) :
    ∃ (r s : ℕ) (A : GL (Fin r) ℝ) (B : GL (Fin s) ℝ), koClass A - koClass B = x := by
  induction x using AddLocalization.ind with | _ y =>
  obtain ⟨a, b, -⟩ := y
  obtain ⟨r, A, rfl⟩ := exists_bundleClass a
  obtain ⟨s, B, rfl⟩ := exists_bundleClass b
  refine ⟨r, s, A, B, ?_⟩
  change AddLocalization.mk (bundleClass A) 0 - AddLocalization.mk (bundleClass B) 0 = _
  rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
  simp only [ZeroMemClass.coe_zero, add_zero, zero_add]

/-- The rank and the first Stiefel–Whitney class determine an element of `KO⁰(S¹)`. -/
@[ext]
theorem KOCircle.ext {x y : KOCircle} (rank : koRank x = koRank y)
    (sign : stiefelWhitney x = stiefelWhitney y) : x = y := by
  obtain ⟨r, s, A, B, h⟩ := exists_koClass_sub (x - y)
  have h₁ : koRank (koClass A - koClass B) = 0 := by rw [h, map_sub, rank, sub_self]
  have h₂ : stiefelWhitney (koClass A - koClass B) = 0 := by rw [h, map_sub, sign, sub_self]
  rw [map_sub, koRank_koClass, koRank_koClass, sub_eq_zero] at h₁
  rw [map_sub, stiefelWhitney_koClass, stiefelWhitney_koClass, sub_eq_zero] at h₂
  have i := holonomyIso_iff.mpr ⟨by exact_mod_cast h₁, Additive.ofMul.injective h₂⟩
  rw [← sub_eq_zero, ← h, koClass_eq_iff.mpr i, sub_self]

/-- The class of a trivial bundle is a multiple of the class of the trivial line bundle. -/
theorem koClass_one : koClass (1 : GL n ℝ) = Fintype.card n • koClass (1 : GL (Fin 1) ℝ) := by
  ext
  · simp [koRank_koClass]
  · simp [stiefelWhitney_koClass]

/-- The Möbius line bundle has the holonomy `-1`. So its first Stiefel–Whitney class is not
trivial. -/
theorem detSign_neg_one : detSign (-1 : GL (Fin 1) ℝ) = -1 := detSign_of_neg (by simp)

/-- **The real K-theory of the circle.** The rank and the first Stiefel–Whitney class define an
isomorphism from `KO⁰(S¹)` to `ℤ × ℤ/2`. -/
def koCircleEquiv : KOCircle ≃+ ℤ × Additive ℤˣ :=
  AddEquiv.ofBijective (koRank.prod stiefelWhitney) <| by
    refine ⟨fun x y h ↦ KOCircle.ext (congrArg Prod.fst h) (congrArg Prod.snd h), fun ⟨k, u⟩ ↦ ?_⟩
    obtain ⟨A, hA⟩ : ∃ A : GL (Fin 1) ℝ, detSign A = u.toMul := by
      rcases Int.units_eq_one_or u.toMul with h | h
      · exact ⟨1, by rw [map_one, h]⟩
      · exact ⟨-1, by rw [detSign_neg_one, h]⟩
    refine ⟨(k - 1) • koClass (1 : GL (Fin 1) ℝ) + koClass A, Prod.ext ?_ ?_⟩
    · simp [koRank_koClass]
    · simp [stiefelWhitney_koClass, hA]

theorem koCircleEquiv_apply (x : KOCircle) : koCircleEquiv x = (koRank x, stiefelWhitney x) := rfl

end Resolution
