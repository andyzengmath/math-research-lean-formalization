module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import GlobalResolutions.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Adhesive.PushoutProduct

/-!
# Lifting of homotopies along Kan fibrations

The fibrations of simplicial sets are the Kan fibrations, by the scoped instance of Mathlib in the
namespace `SSet.modelCategoryQuillen`. This file translates a theorem of Mathlib on
pushout-products, which says that the pushout-product of a monomorphism and an anodyne extension is
an anodyne extension, into statements on homotopies. A homotopy of maps `X ⟶ Y` is a map
`X ⊗ Δ[1] ⟶ Y`, where `X ⊗ Δ[1]` is the product, and `ι₀ ι₁ : X ⟶ X ⊗ Δ[1]` are the inclusions of
its two ends.

* `exists_lift_of_mono_of_anodyne`, `exists_lift_of_anodyne_of_mono`: lifting of a map
  `X × L ⟶ B` along `p : E ⟶ B`, if compatible lifts on `A × L` and on `X × K` are given.
* `anodyneExtensions_ι₀`, `anodyneExtensions_ι₁`: the inclusion of an end of the cylinder is an
  anodyne extension.
* `exists_lift_zero`, `exists_lift_one`: lifting of a homotopy if a lift of one of its ends and a
  lift on a subobject are given.
* `exists_lift_ends_of_anodyne`: lifting of a homotopy if lifts of both ends and a lift on a
  subobject are given.
* `exists_triangle`, `exists_triangle_of_comp`: filling of the horns `Λ[2, 0]` and `Λ[2, 1]` over a
  given triangle.
* `exists_vertical_homotopy`: two lifts of a homotopy with the same start have ends which are
  homotopic over the base.
* `exists_comp_homotopy`: composition of homotopies relative to a subobject.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace GlobalResolutions.CylinderLifting

/-- An anodyne extension is a monomorphism. -/
theorem mono_of_anodyneExtensions {A X : SSet.{u}} {i : A ⟶ X} (hi : anodyneExtensions i) :
    Mono i := by
  have h : anodyneExtensions.{u} ≤ MorphismProperty.monomorphisms SSet := by
    rw [anodyneExtensions_eq_retracts_transfiniteCompositions, MorphismProperty.retracts_le_iff,
      MorphismProperty.transfiniteCompositions_le_iff, MorphismProperty.pushouts_le_iff,
      MorphismProperty.coproducts_le_iff]
    exact J_le_monomorphisms
  exact h i hi

/-- Lifting against a pushout-product, in terms of maps out of products. -/
theorem exists_lift_of_hasLiftingProperty {A X K L E B : SSet.{u}} {i : A ⟶ X} {j : K ⟶ L}
    {p : E ⟶ B}
    (h : HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j).ι p)
    (a : A ⊗ L ⟶ E) (e : X ⊗ K ⟶ E) (b : X ⊗ L ⟶ B) (w : i ▷ K ≫ e = A ◁ j ≫ a)
    (ha : i ▷ L ≫ b = a ≫ p) (he : X ◁ j ≫ b = e ≫ p) :
    ∃ l : X ⊗ L ⟶ E, i ▷ L ≫ l = a ∧ X ◁ j ≫ l = e ∧ l ≫ p = b := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have s : CommSq (sq.isPushout.desc e a w) sq.ι p b := ⟨sq.hom_ext
    ((sq.isPushout.inl_desc_assoc e a w p).trans (he.symm.trans (sq.inl_ι_assoc b).symm))
    ((sq.isPushout.inr_desc_assoc e a w p).trans (ha.symm.trans (sq.inr_ι_assoc b).symm))⟩
  refine ⟨s.lift, ?_, ?_, s.fac_right⟩
  · exact (sq.inr_ι_assoc s.lift).symm.trans
      ((sq.inr ≫= s.fac_left).trans (sq.isPushout.inr_desc e a w))
  · exact (sq.inl_ι_assoc s.lift).symm.trans
      ((sq.inl ≫= s.fac_left).trans (sq.isPushout.inl_desc e a w))

/-- **Lifting in a cylinder, first case.** Let `i : A ⟶ X` be a monomorphism, `j : K ⟶ L` an anodyne
extension and `p : E ⟶ B` a Kan fibration. A map `X × L ⟶ B` lifts to `E` if lifts on `A × L` and
on `X × K` are given which agree on `A × K`. -/
theorem exists_lift_of_mono_of_anodyne {A X K L E B : SSet.{u}} {i : A ⟶ X} [Mono i] {j : K ⟶ L}
    (hj : anodyneExtensions j) {p : E ⟶ B} [Fibration p]
    (a : A ⊗ L ⟶ E) (e : X ⊗ K ⟶ E) (b : X ⊗ L ⟶ B) (w : i ▷ K ≫ e = A ◁ j ≫ a)
    (ha : i ▷ L ≫ b = a ≫ p) (he : X ◁ j ≫ b = e ≫ p) :
    ∃ l : X ⊗ L ⟶ E, i ▷ L ≫ l = a ∧ X ◁ j ≫ l = e ∧ l ≫ p = b :=
  exists_lift_of_hasLiftingProperty (anodyneExtensions_pushoutObjObjι _ hj _ (mem_fibrations p))
    a e b w ha he

/-- **Lifting in a cylinder, second case.** Let `i : A ⟶ X` be an anodyne extension, `j : K ⟶ L` a
monomorphism and `p : E ⟶ B` a Kan fibration. A map `X × L ⟶ B` lifts to `E` if lifts on `A × L`
and on `X × K` are given which agree on `A × K`. -/
theorem exists_lift_of_anodyne_of_mono {A X K L E B : SSet.{u}} {i : A ⟶ X}
    (hi : anodyneExtensions i) {j : K ⟶ L} [Mono j] {p : E ⟶ B} [Fibration p]
    (a : A ⊗ L ⟶ E) (e : X ⊗ K ⟶ E) (b : X ⊗ L ⟶ B) (w : i ▷ K ≫ e = A ◁ j ≫ a)
    (ha : i ▷ L ≫ b = a ≫ p) (he : X ◁ j ≫ b = e ≫ p) :
    ∃ l : X ⊗ L ⟶ E, i ▷ L ≫ l = a ∧ X ◁ j ≫ l = e ∧ l ≫ p = b :=
  exists_lift_of_hasLiftingProperty (anodyneExtensions_pushoutObjObjι' _ hi _ (mem_fibrations p))
    a e b w ha he

/-- The pushout-product of two monomorphisms of simplicial sets is a monomorphism. -/
theorem mono_pushoutProduct {A X K L : SSet.{u}} (i : A ⟶ X) (j : K ⟶ L) [Mono i] [Mono j] :
    Mono (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j).ι :=
  have : Mono (Arrow.mk i).hom := inferInstanceAs (Mono i)
  have : Mono (Arrow.mk j).hom := inferInstanceAs (Mono j)
  inferInstanceAs (Mono (Arrow.mk i □ Arrow.mk j).hom)

/-! ### The ends of the interval -/

/-- The inclusions of the two ends of `Δ[1]` are anodyne extensions. -/
theorem anodyneExtensions_δ (i : Fin 2) : anodyneExtensions (stdSimplex.{u}.δ i) := by
  intro E B p hp
  have : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
  refine ⟨fun {t b} sq => ?_⟩
  have hi : i ≠ i + 1 := by fin_cases i <;> decide
  have hj : ∀ i j : Fin 2, j ≠ i + 1 → j = i := by decide
  obtain ⟨φ, hφ, hφ'⟩ := ((horn.isCompatible_zero_iff_true (i := i + 1)
    (fun _ _ => t)).2 trivial).exists_lift p b (fun j h => by
      obtain rfl := hj i j h
      exact sq.w)
  exact ⟨⟨⟨φ, hφ i hi, hφ'⟩⟩⟩

/-- The map `X × {0} ⟶ X × Δ[1]` which is given by the face `δ 1` of the interval is the
inclusion `ι₀` of the start of the cylinder. -/
@[reassoc]
theorem whiskerLeft_δ_one (X : SSet.{u}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ ι₀ := by
  rw [stdSimplex.δ_one_eq_const]
  rfl

/-- The map `X × {1} ⟶ X × Δ[1]` which is given by the face `δ 0` of the interval is the
inclusion `ι₁` of the end of the cylinder. -/
@[reassoc]
theorem whiskerLeft_δ_zero (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ ι₁ := by
  rw [stdSimplex.δ_zero_eq_const]
  rfl

/-- The projection `X × Δ[0] ⟶ X` is an isomorphism. -/
scoped instance isIso_fst (X : SSet.{u}) : IsIso (fst X Δ[0]) :=
  ⟨lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _),
    by simp⟩

/-- The inclusion of `X × {0}` into the cylinder is an anodyne extension. -/
theorem anodyneExtensions_ι₀ (X : SSet.{u}) : anodyneExtensions (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso anodyneExtensions (fst X Δ[0]),
    ← whiskerLeft_δ_one]
  exact (anodyneExtensions_δ 1).whiskerLeft X

/-- The inclusion of `X × {1}` into the cylinder is an anodyne extension. -/
theorem anodyneExtensions_ι₁ (X : SSet.{u}) : anodyneExtensions (ι₁ : X ⟶ X ⊗ Δ[1]) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso anodyneExtensions (fst X Δ[0]),
    ← whiskerLeft_δ_zero]
  exact (anodyneExtensions_δ 0).whiskerLeft X

section

variable {A X E B : SSet.{u}} {i : A ⟶ X} {p : E ⟶ B}

/-- **Lifting and extension of homotopies.** Let `i : A ⟶ X` be a monomorphism and `p : E ⟶ B` a Kan
fibration. A homotopy `b : X × Δ[1] ⟶ B` lifts to `E` if a lift `e` of its start and a lift `a` of
its restriction to `A` are given, which agree on `A × {0}`. -/
theorem exists_lift_zero [Mono i] [Fibration p] (a : A ⊗ Δ[1] ⟶ E) (e : X ⟶ E)
    (b : X ⊗ Δ[1] ⟶ B) (w : i ≫ e = ι₀ ≫ a) (ha : i ▷ Δ[1] ≫ b = a ≫ p) (he : ι₀ ≫ b = e ≫ p) :
    ∃ l : X ⊗ Δ[1] ⟶ E, i ▷ Δ[1] ≫ l = a ∧ ι₀ ≫ l = e ∧ l ≫ p = b := by
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_lift_of_mono_of_anodyne (i := i) (anodyneExtensions_δ 1) (p := p)
    a (fst X Δ[0] ≫ e) b (by simp [whiskerLeft_δ_one, w]) ha (by simp [whiskerLeft_δ_one, he])
  refine ⟨l, h₁, ?_, h₃⟩
  rw [← cancel_epi (fst X Δ[0]), ← h₂, whiskerLeft_δ_one, Category.assoc]

/-- The analogue of `exists_lift_zero` for the other end: a homotopy lifts if a lift of its end and
a compatible lift of its restriction to `A` are given. -/
theorem exists_lift_one [Mono i] [Fibration p] (a : A ⊗ Δ[1] ⟶ E) (e : X ⟶ E)
    (b : X ⊗ Δ[1] ⟶ B) (w : i ≫ e = ι₁ ≫ a) (ha : i ▷ Δ[1] ≫ b = a ≫ p) (he : ι₁ ≫ b = e ≫ p) :
    ∃ l : X ⊗ Δ[1] ⟶ E, i ▷ Δ[1] ≫ l = a ∧ ι₁ ≫ l = e ∧ l ≫ p = b := by
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_lift_of_mono_of_anodyne (i := i) (anodyneExtensions_δ 0) (p := p)
    a (fst X Δ[0] ≫ e) b (by simp [whiskerLeft_δ_zero, w]) ha (by simp [whiskerLeft_δ_zero, he])
  refine ⟨l, h₁, ?_, h₃⟩
  rw [← cancel_epi (fst X Δ[0]), ← h₂, whiskerLeft_δ_zero, Category.assoc]

end

/-- The two ends of `Δ[1]` as a map from two points. -/
private noncomputable def twoEnds : Boundary.ends Δ[0] ⟶ (Δ[1] : SSet.{u}) :=
  Boundary.pair (const (stdSimplex.obj₀Equiv.symm 0)) (const (stdSimplex.obj₀Equiv.symm 1))

private instance : Mono twoEnds.{u} := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ twoEnds fun n => ?_
  induction n using Opposite.rec with
  | op n =>
    cases n with
    | mk m =>
      rw [mono_iff_injective]
      have hx (x y : (Δ[0] : SSet.{u}) _⦋m⦌) : x = y :=
        SSet.yonedaEquiv.symm.injective stdSimplex.ext₀
      rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ h
      · exact Prod.ext (hx x y) rfl
      · have h' : (0 : Fin 2) = 1 := congrArg (fun z => z 0) h
        contradiction
      · have h' : (1 : Fin 2) = 0 := congrArg (fun z => z 0) h
        contradiction
      · exact Prod.ext (hx x y) rfl

/-- The map from the two copies of `X` which is given by `e₀` and `e₁`. -/
private def onEnds {X E : SSet.{u}} (e₀ e₁ : X ⟶ E) : X ⊗ Boundary.ends Δ[0] ⟶ E where
  app n := ↾fun x => if x.2.2 then e₁.app n x.1 else e₀.app n x.1
  naturality m n θ := by
    ext ⟨x, y, b⟩
    cases b
    · exact congr($(e₀.naturality θ) x)
    · exact congr($(e₁.naturality θ) x)

section

variable {A X E B : SSet.{u}} {i : A ⟶ X} {p : E ⟶ B}

private theorem whiskerLeft_twoEnds_iff {l : X ⊗ Δ[1] ⟶ E} {e₀ e₁ : X ⟶ E} :
    X ◁ twoEnds ≫ l = onEnds e₀ e₁ ↔ ι₀ ≫ l = e₀ ∧ ι₁ ≫ l = e₁ := by
  constructor
  · intro h
    constructor
    · ext n x
      exact congr($(h).app n (x, (stdSimplex.isTerminalObj₀.from X).app n x, false))
    · ext n x
      exact congr($(h).app n (x, (stdSimplex.isTerminalObj₀.from X).app n x, true))
  · rintro ⟨rfl, rfl⟩
    ext n ⟨x, y, _ | _⟩ <;> rfl

private theorem whiskerRight_onEnds {e₀ e₁ : X ⟶ E} :
    i ▷ Boundary.ends Δ[0] ≫ onEnds e₀ e₁ = onEnds (i ≫ e₀) (i ≫ e₁) := by
  ext n ⟨x, y, _ | _⟩ <;> rfl

private theorem onEnds_comp {e₀ e₁ : X ⟶ E} :
    onEnds e₀ e₁ ≫ p = onEnds (e₀ ≫ p) (e₁ ≫ p) := by
  ext n ⟨x, y, _ | _⟩ <;> rfl

/-- **Lifting and extension of homotopies with prescribed ends.** Let `i : A ⟶ X` be an anodyne
extension and `p : E ⟶ B` a Kan fibration. A homotopy `b : X × Δ[1] ⟶ B` lifts to `E` if lifts `e₀`
and `e₁` of its two ends and a compatible lift `a` of its restriction to `A` are given. -/
theorem exists_lift_ends_of_anodyne (hi : anodyneExtensions i) [Fibration p] (a : A ⊗ Δ[1] ⟶ E)
    (e₀ e₁ : X ⟶ E) (b : X ⊗ Δ[1] ⟶ B) (w₀ : i ≫ e₀ = ι₀ ≫ a) (w₁ : i ≫ e₁ = ι₁ ≫ a)
    (ha : i ▷ Δ[1] ≫ b = a ≫ p) (he₀ : ι₀ ≫ b = e₀ ≫ p) (he₁ : ι₁ ≫ b = e₁ ≫ p) :
    ∃ l : X ⊗ Δ[1] ⟶ E, i ▷ Δ[1] ≫ l = a ∧ ι₀ ≫ l = e₀ ∧ ι₁ ≫ l = e₁ ∧ l ≫ p = b := by
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_lift_of_anodyne_of_mono (i := i) hi (j := twoEnds) (p := p)
    a (onEnds e₀ e₁) b (by rw [whiskerRight_onEnds, whiskerLeft_twoEnds_iff.2 ⟨w₀.symm, w₁.symm⟩])
    ha (by rw [onEnds_comp, whiskerLeft_twoEnds_iff.2 ⟨he₀, he₁⟩])
  obtain ⟨h₄, h₅⟩ := whiskerLeft_twoEnds_iff.1 h₂
  exact ⟨l, h₁, h₄, h₅, h₃⟩

end

/-! ### Filling of triangles -/

/-- Filling of a horn `Λ[2, 0]` in a Kan fibration `q : Z ⟶ W`: two edges `e₁ : 0 ⟶ 2` and
`e₂ : 0 ⟶ 1` of `Z` with the same source are two sides of a triangle over a given triangle `b`
of `W`, if their images in `W` are the corresponding sides of `b`. -/
theorem exists_triangle {Z W : SSet.{u}} {q : Z ⟶ W} [Fibration q] {e₁ e₂ : Δ[1] ⟶ Z}
    {b : Δ[2] ⟶ W} (h : stdSimplex.δ 1 ≫ e₁ = stdSimplex.δ 1 ≫ e₂)
    (h₁ : stdSimplex.δ 1 ≫ b = e₁ ≫ q) (h₂ : stdSimplex.δ 2 ≫ b = e₂ ≫ q) :
    ∃ φ : Δ[2] ⟶ Z, stdSimplex.δ 1 ≫ φ = e₁ ∧ stdSimplex.δ 2 ≫ φ = e₂ ∧ φ ≫ q = b := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ Z := fun j _ => if j = 1 then e₁ else e₂
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by revert j k; decide
    exact h
  obtain ⟨φ, hφ, hφ'⟩ := hf.exists_lift q b (fun j hj => by
    obtain rfl | rfl : j = 1 ∨ j = 2 := by revert j; decide
    · exact h₁.symm
    · exact h₂.symm)
  exact ⟨φ, hφ 1 (by decide), hφ 2 (by decide), hφ'⟩

/-- Filling of a horn `Λ[2, 1]` in a Kan fibration `q : Z ⟶ W`: two edges `e₂ : 0 ⟶ 1` and
`e₀ : 1 ⟶ 2` of `Z` such that `e₂` ends where `e₀` starts are two sides of a triangle over a given
triangle `b` of `W`, if their images in `W` are the corresponding sides of `b`. -/
theorem exists_triangle_of_comp {Z W : SSet.{u}} {q : Z ⟶ W} [Fibration q] {e₀ e₂ : Δ[1] ⟶ Z}
    {b : Δ[2] ⟶ W} (h : stdSimplex.δ 0 ≫ e₂ = stdSimplex.δ 1 ≫ e₀)
    (h₀ : stdSimplex.δ 0 ≫ b = e₀ ≫ q) (h₂ : stdSimplex.δ 2 ≫ b = e₂ ≫ q) :
    ∃ φ : Δ[2] ⟶ Z, stdSimplex.δ 0 ≫ φ = e₀ ∧ stdSimplex.δ 2 ≫ φ = e₂ ∧ φ ≫ q = b := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), (Δ[1] : SSet.{u}) ⟶ Z := fun j _ => if j = 0 then e₀ else e₂
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by revert j k; decide
    exact h.symm
  obtain ⟨φ, hφ, hφ'⟩ := hf.exists_lift q b (fun j hj => by
    obtain rfl | rfl : j = 0 ∨ j = 2 := by revert j; decide
    · exact h₀.symm
    · exact h₂.symm)
  exact ⟨φ, hφ 0 (by decide), hφ 2 (by decide), hφ'⟩

/-- **Composition of homotopies over a base.** Let `p : E ⟶ B` be a Kan fibration. Let `H₁` and `H₂`
be homotopies of maps `X ⟶ E` with the same start, and let `b : X × Δ[2] ⟶ B` be a family of
triangles whose sides `0 ⟶ 2` and `0 ⟶ 1` are the images of `H₁` and `H₂`. Then there is a homotopy
from the end of `H₂` to the end of `H₁` whose image in `B` is the side `1 ⟶ 2` of `b`. -/
theorem exists_homotopy_of_triangle {X E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {H₁ H₂ : X ⊗ Δ[1] ⟶ E} {b : X ⊗ Δ[2] ⟶ B} (h : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (h₁ : X ◁ stdSimplex.δ 1 ≫ b = H₁ ≫ p) (h₂ : X ◁ stdSimplex.δ 2 ≫ b = H₂ ≫ p) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₀ ≫ H = ι₁ ≫ H₂ ∧ ι₁ ≫ H = ι₁ ≫ H₁ ∧
      H ≫ p = X ◁ stdSimplex.δ 0 ≫ b := by
  obtain ⟨φ, hφ₁, hφ₂, hφ⟩ := exists_triangle (q := (ihom X).map p)
    (e₁ := MonoidalClosed.curry H₁) (e₂ := MonoidalClosed.curry H₂) (b := MonoidalClosed.curry b)
    (by rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_δ_one, Category.assoc, Category.assoc, h])
    (by rw [← MonoidalClosed.curry_natural_left, h₁, MonoidalClosed.curry_natural_right])
    (by rw [← MonoidalClosed.curry_natural_left, h₂, MonoidalClosed.curry_natural_right])
  have hΦ₁ : X ◁ stdSimplex.δ 1 ≫ MonoidalClosed.uncurry φ = H₁ := by
    rw [← MonoidalClosed.uncurry_natural_left, hφ₁, MonoidalClosed.uncurry_curry]
  have hΦ₂ : X ◁ stdSimplex.δ 2 ≫ MonoidalClosed.uncurry φ = H₂ := by
    rw [← MonoidalClosed.uncurry_natural_left, hφ₂, MonoidalClosed.uncurry_curry]
  have hΦ : MonoidalClosed.uncurry φ ≫ p = b := by
    rw [← MonoidalClosed.uncurry_natural_right, hφ, MonoidalClosed.uncurry_curry]
  refine ⟨X ◁ stdSimplex.δ 0 ≫ MonoidalClosed.uncurry φ, ?_, ?_, by rw [Category.assoc, hΦ]⟩
  · have h₃ : (stdSimplex.{u}.δ 1 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 0 =
        stdSimplex.δ 0 ≫ stdSimplex.δ 2 :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)).symm
    rw [← cancel_epi (fst X Δ[0]), ← whiskerLeft_δ_one_assoc, ← whiskerLeft_comp_assoc, h₃,
      whiskerLeft_comp_assoc, hΦ₂, whiskerLeft_δ_zero_assoc]
  · have h₃ : (stdSimplex.{u}.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 0 =
        stdSimplex.δ 0 ≫ stdSimplex.δ 1 :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 0) (by decide)).symm
    rw [← cancel_epi (fst X Δ[0]), ← whiskerLeft_δ_zero_assoc, ← whiskerLeft_comp_assoc, h₃,
      whiskerLeft_comp_assoc, hΦ₁, whiskerLeft_δ_zero_assoc]

/-- **Uniqueness of lifted homotopies.** Let `p : E ⟶ B` be a Kan fibration. If two homotopies `H₁`
and `H₂` of maps `X ⟶ E` have the same start and the same image in `B`, then the end of `H₂` is
homotopic to the end of `H₁` by a homotopy whose image in `B` is constant. -/
theorem exists_vertical_homotopy {X E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {H₁ H₂ : X ⊗ Δ[1] ⟶ E} (h : ι₀ ≫ H₁ = ι₀ ≫ H₂) (hp : H₁ ≫ p = H₂ ≫ p) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₀ ≫ H = ι₁ ≫ H₂ ∧ ι₁ ≫ H = ι₁ ≫ H₁ ∧
      H ≫ p = fst X Δ[1] ≫ ι₁ ≫ H₁ ≫ p := by
  have h₀ : (stdSimplex.{u}.δ 0 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 1 =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 :=
    stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)
  have h₁ : (stdSimplex.{u}.δ 1 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ :=
    stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have h₂ : (stdSimplex.{u}.δ 2 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ :=
    stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_homotopy_of_triangle (p := p)
    (b := X ◁ stdSimplex.σ 1 ≫ H₁ ≫ p) h
    (by rw [← whiskerLeft_comp_assoc, h₁, whiskerLeft_id, Category.id_comp])
    (by rw [← whiskerLeft_comp_assoc, h₂, whiskerLeft_id, Category.id_comp, hp])
  refine ⟨H, hH₀, hH₁, ?_⟩
  rw [hH, ← whiskerLeft_comp_assoc, h₀, whiskerLeft_comp_assoc, whiskerLeft_δ_zero_assoc,
    whiskerLeft_fst_assoc]

/-- **Composition of homotopies relative to a subobject.** Let `i : A ⟶ X` be a monomorphism and `Y`
a Kan complex. Let `H₁` and `H₂` be homotopies of maps `X ⟶ Y` such that the end of `H₁` is the
start of `H₂`, and suppose that `H₁` is constant on `A`. Then there is a homotopy from the start of
`H₁` to the end of `H₂` which agrees with `H₂` on `A`. -/
theorem exists_comp_homotopy {A X Y : SSet.{u}} {i : A ⟶ X} [Mono i] [KanComplex Y]
    {H₁ H₂ : X ⊗ Δ[1] ⟶ Y} (h : ι₁ ≫ H₁ = ι₀ ≫ H₂)
    (h₁ : i ▷ Δ[1] ≫ H₁ = fst A Δ[1] ≫ i ≫ ι₁ ≫ H₁) :
    ∃ H : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = ι₀ ≫ H₁ ∧ ι₁ ≫ H = ι₁ ≫ H₂ ∧
      i ▷ Δ[1] ≫ H = i ▷ Δ[1] ≫ H₂ := by
  have h₂ : (stdSimplex.{u}.δ 0 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
    stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
  have h₃ : (stdSimplex.{u}.δ 1 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
    stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
  have h₄ : (stdSimplex.{u}.δ 2 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 0 =
      stdSimplex.σ 0 ≫ stdSimplex.δ 1 :=
    stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
  obtain ⟨φ, hφ₀, hφ₂, hφ⟩ := exists_triangle_of_comp (q := (MonoidalClosed.pre i).app Y)
    (e₀ := MonoidalClosed.curry H₂) (e₂ := MonoidalClosed.curry H₁)
    (b := MonoidalClosed.curry (A ◁ stdSimplex.σ 0 ≫ i ▷ Δ[1] ≫ H₂))
    (by rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_δ_zero, whiskerLeft_δ_one, Category.assoc, Category.assoc, h])
    (by rw [← MonoidalClosed.curry_natural_left, ← whiskerLeft_comp_assoc, h₂, whiskerLeft_id,
      Category.id_comp, MonoidalClosed.curry_pre_app])
    (by rw [← MonoidalClosed.curry_natural_left, ← whiskerLeft_comp_assoc, h₄,
      whiskerLeft_comp_assoc, whiskerLeft_δ_one_assoc, whiskerLeft_fst_assoc, ι₀_comp_assoc,
      MonoidalClosed.curry_pre_app, h₁, h])
  have hΦ₀ : X ◁ stdSimplex.δ 0 ≫ MonoidalClosed.uncurry φ = H₂ := by
    rw [← MonoidalClosed.uncurry_natural_left, hφ₀, MonoidalClosed.uncurry_curry]
  have hΦ₂ : X ◁ stdSimplex.δ 2 ≫ MonoidalClosed.uncurry φ = H₁ := by
    rw [← MonoidalClosed.uncurry_natural_left, hφ₂, MonoidalClosed.uncurry_curry]
  have hΦ : i ▷ Δ[2] ≫ MonoidalClosed.uncurry φ = A ◁ stdSimplex.σ 0 ≫ i ▷ Δ[1] ≫ H₂ := by
    apply MonoidalClosed.curry_injective
    rw [← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry, hφ]
  refine ⟨X ◁ stdSimplex.δ 1 ≫ MonoidalClosed.uncurry φ, ?_, ?_, ?_⟩
  · have h₅ : (stdSimplex.{u}.δ 1 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 1 =
        stdSimplex.δ 1 ≫ stdSimplex.δ 2 :=
      (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl).symm
    rw [← cancel_epi (fst X Δ[0]), ← whiskerLeft_δ_one_assoc, ← whiskerLeft_comp_assoc, h₅,
      whiskerLeft_comp_assoc, hΦ₂, whiskerLeft_δ_one_assoc]
  · have h₅ : (stdSimplex.{u}.δ 0 : Δ[0] ⟶ Δ[1]) ≫ stdSimplex.δ 1 =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
      stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl
    rw [← cancel_epi (fst X Δ[0]), ← whiskerLeft_δ_zero_assoc, ← whiskerLeft_comp_assoc, h₅,
      whiskerLeft_comp_assoc, hΦ₀, whiskerLeft_δ_zero_assoc]
  · rw [← whisker_exchange_assoc, hΦ, ← whiskerLeft_comp_assoc, h₃, whiskerLeft_id,
      Category.id_comp]

end GlobalResolutions.CylinderLifting
