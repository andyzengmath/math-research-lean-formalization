module

public import GlobalResolutions.FaceRetraction
public import GlobalResolutions.Matching
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

@[expose] public section

/-!
# A finite index category for boundary limits

The full subcategory of degree `n` simplices in the category of elements
of `∂Δ[n]` is finite and initial. Retractions onto images connect all
factorizations of a boundary simplex through that degree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v w

namespace GlobalResolutions.Poly

namespace BoundaryIndex

private abbrev K (n : ℕ) := (∂Δ[n] : SSet.{0})

private abbrev Index (n : ℕ) :=
  InducedCategory (K n).Elements ((K n).elementsMk (op ⦋n⦌))

private abbrev inclusion (n : ℕ) : Index n ⥤ (K n).Elements :=
  inducedFunctor ((K n).elementsMk (op ⦋n⦌))

private instance (n : ℕ) : FinCategory (Index n) where
  fintypeObj := Fintype.ofFinite ((K n) _⦋n⦌)
  fintypeHom x y := by
    have : Finite (x ⟶ y) :=
      Finite.of_injective (fun f : x ⟶ y => f.hom.hom.unop) fun _ _ h =>
        InducedCategory.hom_ext (Functor.Elements.hom_ext (congrArg Quiver.Hom.op h))
    exact Fintype.ofFinite _

variable {n : ℕ}

private abbrev operatorOf {m : SimplexCategoryᵒᵖ} (σ : (K n).obj m) : m.unop ⟶ ⦋n⦌ :=
  SSet.stdSimplex.objEquiv σ.val

/-- Retract onto the image of a boundary simplex. Any endomorphism fixing
that simplex also fixes the retraction. -/
private theorem retract {m : SimplexCategoryᵒᵖ} (σ : (K n).obj m) :
    ∃ a : (K n) _⦋n⦌, operatorOf σ ≫ operatorOf a = operatorOf σ ∧
      ∀ b : ⦋n⦌ ⟶ ⦋n⦌, operatorOf σ ≫ b = operatorOf σ → operatorOf a ≫ b = operatorOf a := by
  let f := operatorOf σ
  let S := Finset.univ.image f.toOrderHom
  obtain ⟨r, hr, hfix⟩ := face_retraction S (Finset.univ_nonempty.image _)
  have hr' (i) : ∃ j, f.toOrderHom j = r i := by simpa [S] using hr i
  let a : (K n) _⦋n⦌ := ⟨SSet.stdSimplex.objEquiv.symm r, by
    intro h
    apply σ.property
    intro i
    obtain ⟨j, hj⟩ := h i
    obtain ⟨k, hk⟩ := hr' j
    exact ⟨k, hk.trans hj⟩⟩
  refine ⟨a, ?_, ?_⟩
  · apply SimplexCategory.Hom.ext
    exact DFunLike.ext _ _ fun i => hfix _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro b hb
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i => ?_
    change b (r i) = r i
    obtain ⟨j, hj⟩ := hr' i
    rw [← hj]
    exact SimplexCategory.congr_toOrderHom_apply hb j

/-- A degree-`n` operator `a` fixing `x` gives the factorization `x = x ≫ a`. -/
private def factor (x : (K n).Elements) (a : Index n)
    (ha : operatorOf x.val ≫ operatorOf a = operatorOf x.val) :
    CostructuredArrow (inclusion n) x :=
  CostructuredArrow.mk (Y := a) (Functor.Elements.homMk (operatorOf x.val).op
    (Subtype.ext (SSet.stdSimplex.objEquiv.injective ha)))

private theorem comm {x : (K n).Elements} (r : CostructuredArrow (inclusion n) x) :
    r.hom.hom.unop ≫ operatorOf r.left = operatorOf x.val :=
  congrArg operatorOf r.hom.map_val

/-- If `x = θ ≫ r` and `r ≫ a = r`, then `r` gives a morphism from the
factorization `x = x ≫ a` to the one through `r`. -/
private def fromFactor {x : (K n).Elements} (a : Index n)
    (ha : operatorOf x.val ≫ operatorOf a = operatorOf x.val)
    (r : CostructuredArrow (inclusion n) x)
    (hr : operatorOf r.left ≫ operatorOf a = operatorOf r.left) : factor x a ha ⟶ r :=
  CostructuredArrow.homMk
    (InducedCategory.homMk (Functor.Elements.homMk (operatorOf r.left).op
      (Subtype.ext (SSet.stdSimplex.objEquiv.injective hr))))
    (Functor.Elements.hom_ext (congrArg Quiver.Hom.op (comm r)))

private instance (n : ℕ) : (inclusion n).Initial where
  out x := by
    obtain ⟨a, ha, hfix⟩ := retract x.val
    let p := factor x a ha
    have : Nonempty (CostructuredArrow (inclusion n) x) := ⟨p⟩
    have link (r : CostructuredArrow (inclusion n) x) : Zigzag r p := by
      -- The retraction onto the image of `r.left` fixes both `r.left` and `a`.
      obtain ⟨b, hb, _⟩ := retract r.left
      have hx : operatorOf x.val ≫ operatorOf b = operatorOf x.val := by
        rw [← comm r, Category.assoc, hb]
      exact Zigzag.of_inv_hom (fromFactor b hx r hb) (fromFactor b hx p (hfix _ hx))
    exact zigzag_isConnected fun r s => (link r).trans (link s).symm

end BoundaryIndex

/-- Finite limits suffice to form the matching object for any boundary. -/
theorem hasLimit_boundary {C : Type u} [Category.{0} C] [HasFiniteLimits C]
    (n : ℕ) (D : SimplicialObject C) :
    HasLimit (Frame.testDiagram (∂Δ[n] : SSet.{0}) D) :=
  Functor.Initial.hasLimit_of_comp (BoundaryIndex.inclusion n)

/-- A functor preserving finite limits preserves the limit over all the
simplices of a boundary, including the empty boundary in dimension zero. -/
theorem preserves_boundary {C : Type u} [Category.{0} C] {E : Type w} [Category.{v} E]
    (n : ℕ) (D : SimplicialObject C) (F : C ⥤ E) [PreservesFiniteLimits F] :
    PreservesLimit (Frame.testDiagram (∂Δ[n] : SSet.{0}) D) F :=
  Functor.Initial.preservesLimit_of_comp (BoundaryIndex.inclusion n)

end GlobalResolutions.Poly
