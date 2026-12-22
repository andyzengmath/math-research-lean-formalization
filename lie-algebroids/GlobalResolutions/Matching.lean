module

public import GlobalResolutions.Mapping
public import Mathlib.CategoryTheory.Elements

@[expose] public section

/-!
# Matching objects from a simplicial cotensor diagram

A test simplicial set indexes a limit by its category of elements. Mapping out
of the fixed strict object identifies cones on that diagram with simplicial maps.
Specializing to the boundaries gives the matching objects of a frame.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v

namespace GlobalResolutions.Frame

variable {C : Type u} [Category.{v} C]

/-- The mapping simplicial set in each target. -/
abbrev mapsOf (Q : C) (D : C ⥤ SimplicialObject C) : C ⥤ SSet.{v} :=
  D ⋙ (SimplicialObject.whiskering C (Type v)).obj (coyoneda.obj (op Q))

/-- Evaluation of the strict diagram at the simplex of dimension `n`. -/
abbrev evalCell (D : C ⥤ SimplicialObject C) (n : ℕ) : C ⥤ C :=
  D ⋙ (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋n⦌)

section Test

variable (Q : C) (K : SSet.{v}) (A : SimplicialObject C)

/-- A copy of `A.obj i` for each test simplex in degree `i`. -/
abbrev testDiagram : K.Elements ⥤ C :=
  Functor.Elements.π K ⋙ A

/-- A simplicial map assigns compatible arrows to the test simplices. -/
def mapCone (a : K ⟶ A ⋙ coyoneda.obj (op Q)) : Cone (testDiagram K A) where
  pt := Q
  π :=
    { app := fun e => a.app e.obj e.val
      naturality := by
        intro e e' f
        have h := a.naturality_apply f.hom e.val
        rw [f.map_val] at h
        exact (Category.id_comp (show Q ⟶ A.obj e'.obj from a.app e'.obj e'.val)).trans h }

variable [HasLimit (testDiagram K A)]

/-- The projections of a map into the limit form a simplicial map. -/
def limitToMap (b : Q ⟶ limit (testDiagram K A)) : K ⟶ A ⋙ coyoneda.obj (op Q) where
  app i := ↾fun x => b ≫ limit.π (testDiagram K A) (K.elementsMk i x)
  naturality := by
    intro i j θ
    ext x
    let e := K.elementsMk i x
    let e' := K.elementsMk j (K.map θ x)
    let f : e ⟶ e' := Functor.Elements.homMk θ rfl
    change b ≫ limit.π _ e' = (b ≫ limit.π _ e) ≫ (testDiagram K A).map f
    rw [Category.assoc, limit.w]

/-- Representation of maps from a test by the limit over its simplices. -/
def testEquiv : (K ⟶ A ⋙ coyoneda.obj (op Q)) ≃ (Q ⟶ limit (testDiagram K A)) where
  toFun a := limit.lift _ (mapCone Q K A a)
  invFun := limitToMap Q K A
  left_inv a := by
    ext i x
    exact limit.lift_π (mapCone Q K A a) (K.elementsMk i x)
  right_inv b := by
    apply limit.hom_ext
    intro e
    exact limit.lift_π (mapCone Q K A (limitToMap Q K A b)) e

theorem testEquiv_π (a : K ⟶ A ⋙ coyoneda.obj (op Q)) (e : K.Elements) :
    testEquiv Q K A a ≫ limit.π (testDiagram K A) e = a.app e.obj e.val :=
  limit.lift_π (mapCone Q K A a) e

/-- Restrict the universal simplex to a test mapping into it. -/
def restrictAt (n : ℕ) (a : K ⟶ Δ[n]) :
    A.obj (op ⦋n⦌) ⟶ limit (testDiagram K A) :=
  testEquiv (A.obj (op ⦋n⦌)) K A (a ≫ SSet.yonedaEquiv.symm (𝟙 _))

theorem restrictAt_π (n : ℕ) (a : K ⟶ Δ[n]) (e : K.Elements) :
    restrictAt K A n a ≫ limit.π (testDiagram K A) e =
      A.map (SSet.stdSimplex.objEquiv (a.app e.obj e.val)).op := by
  rw [restrictAt, testEquiv_π]
  exact Category.id_comp _

theorem testEquiv_restrict (n : ℕ) (a : K ⟶ Δ[n])
    (b : Δ[n] ⟶ A ⋙ coyoneda.obj (op Q)) :
    testEquiv Q K A (a ≫ b) =
      (show Q ⟶ A.obj (op ⦋n⦌) from SSet.yonedaEquiv b) ≫ restrictAt K A n a := by
  obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  rw [Equiv.apply_symm_apply]
  apply limit.hom_ext
  intro e
  rw [testEquiv_π, Category.assoc, restrictAt_π]
  rfl

end Test

section Targets

variable (D : C ⥤ SimplicialObject C) (K : SSet.{v})
  [∀ Y, HasLimit (testDiagram K (D.obj Y))]

/-- Take the test limit functorially in the strict target. -/
@[implicit_reducible] def matchingFor : C ⥤ C where
  obj Y := limit (testDiagram K (D.obj Y))
  map p := limMap (Functor.whiskerLeft (Functor.Elements.π K) (D.map p))
  map_id Y := by
    apply limit.hom_ext
    intro e
    rw [limMap_π, D.map_id]
    simp
  map_comp p q := by
    apply limit.hom_ext
    intro e
    rw [limMap_π, Category.assoc, limMap_π, ← Category.assoc, limMap_π, D.map_comp]
    simp

theorem matchingFor_map_π {Y Z : C} (p : Y ⟶ Z) (e : K.Elements) :
    (matchingFor D K).map p ≫ limit.π (testDiagram K (D.obj Z)) e =
      limit.π (testDiagram K (D.obj Y)) e ≫ (D.map p).app e.obj :=
  limMap_π (Functor.whiskerLeft (Functor.Elements.π K) (D.map p)) e

theorem testEquiv_natural (Q : C) {Y Z : C} (p : Y ⟶ Z) (a : K ⟶ (mapsOf Q D).obj Y) :
    testEquiv Q K (D.obj Z) (a ≫ (mapsOf Q D).map p) =
      testEquiv Q K (D.obj Y) a ≫ (matchingFor D K).map p := by
  apply limit.hom_ext
  intro e
  rw [testEquiv_π, Category.assoc, matchingFor_map_π, ← Category.assoc, testEquiv_π]
  rfl

/-- Restrict along the given simplicial map, naturally in the target. -/
def restrictAlong (n : ℕ) (a : K ⟶ Δ[n]) : evalCell D n ⟶ matchingFor D K where
  app Y := restrictAt K (D.obj Y) n a
  naturality := by
    intro Y Z p
    apply limit.hom_ext
    intro e
    rw [Category.assoc, Category.assoc, restrictAt_π, matchingFor_map_π,
      ← Category.assoc, restrictAt_π]
    exact ((D.map p).naturality _).symm

end Targets

section Diagram

variable (Q : C) (D : C ⥤ SimplicialObject C) (c : 𝟭 C ⟶ evalCell D 0)
  [∀ (n : ℕ) (Y : C), HasLimit (testDiagram (∂Δ[n] : SSet.{v}) (D.obj Y))]

/-- A strict simplicial diagram with constants supplies all the representation
and naturality data of a frame, using just its boundary limits. -/
def ofDiagram : Frame.{u,v,v} Q where
  maps := mapsOf Q D
  cell := evalCell D
  matching n := matchingFor D (∂Δ[n] : SSet.{v})
  restrict n := restrictAlong D (∂Δ[n] : SSet.{v}) n ∂Δ[n].ι
  const₀ := c
  cellRep _ _ := SSet.yonedaEquiv
  matchRep n Y := testEquiv Q (∂Δ[n] : SSet.{v}) (D.obj Y)
  cell_natural _ _ _ p b := SSet.yonedaEquiv_comp b ((mapsOf Q D).map p)
  match_natural n _ _ p a := testEquiv_natural D (∂Δ[n] : SSet.{v}) Q p a
  restrict_rep n Y b := testEquiv_restrict Q (∂Δ[n] : SSet.{v}) (D.obj Y) n ∂Δ[n].ι b

/-- Evaluation of the represented boundary map at an individual test simplex. -/
theorem ofDiagram_matchRep_π (n : ℕ) (Y : C)
    (a : (∂Δ[n] : SSet) ⟶ (ofDiagram Q D c).maps.obj Y)
    (e : (∂Δ[n] : SSet.{v}).Elements) :
    (ofDiagram Q D c).matchRep n Y a ≫ limit.π (testDiagram (∂Δ[n] : SSet) (D.obj Y)) e =
      a.app e.obj e.val :=
  testEquiv_π Q _ _ a e

/-- Each component of the matching restriction is the simplicial operator in `D`
determined by the corresponding boundary simplex. -/
theorem ofDiagram_restrict_π (n : ℕ) (Y : C) (e : (∂Δ[n] : SSet.{v}).Elements) :
    ((ofDiagram Q D c).restrict n).app Y ≫ limit.π (testDiagram (∂Δ[n] : SSet) (D.obj Y)) e =
      (D.obj Y).map (SSet.stdSimplex.objEquiv (∂Δ[n].ι.app e.obj e.val)).op :=
  restrictAt_π _ _ n ∂Δ[n].ι e

@[simp] theorem ofDiagram_vertex {Z : C} (a : Q ⟶ Z) :
    (ofDiagram Q D c).vertex a = a ≫ c.app Z :=
  SSet.yonedaEquiv.apply_symm_apply _

/-- The empty boundary gives the terminal object in the strict category. -/
def ofDiagram_matching_zero_isTerminal (Y : C) :
    IsTerminal (((ofDiagram Q D c).matching 0).obj Y) := by
  have h : IsInitial (∂Δ[0] : SSet.{v}) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  refine IsTerminal.ofUniqueHom
    (fun X => testEquiv X (∂Δ[0] : SSet.{v}) (D.obj Y) (h.to _)) ?_
  intro X f
  obtain ⟨a, rfl⟩ := (testEquiv X (∂Δ[0] : SSet.{v}) (D.obj Y)).surjective f
  exact congrArg _ (h.hom_ext _ _)

end Diagram

end GlobalResolutions.Frame
