module

public import GlobalResolutions.TestSite
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf

@[expose] public section

/-!
# Transport of a simplicial sheaf along equivalences of sections

First transport the restrictions of each sheaf, then the simplicial maps.
Both functors use the given types of sections definitionally.
-/

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace GlobalResolutions.Kernel.Bar.TestOpen

variable (X : SimplicialObject (Sheaf testTopology (Type u)))
    (B : ℕ → TestOpen → Type u)
    (e : ∀ n U, B n U ≃ (X.obj (op ⦋n⦌)).obj.obj (op U))

/-- The sheaf in a fixed degree, with restriction maps conjugated by `e`. -/
def transportLevel (n : SimplexCategoryᵒᵖ) : Sheaf testTopology (Type u) where
  obj := (X.obj n).obj.copyObj (fun U => B n.unop.len U.unop)
    (fun U => (e n.unop.len U.unop).symm.toIso)
  property := (Presheaf.isSheaf_of_iso_iff ((X.obj n).obj.isoCopyObj _ _)).mp
    (X.obj n).property

/-- The comparison at each degree is an isomorphism of sheaves. -/
def transportLevelIso (n : SimplexCategoryᵒᵖ) : X.obj n ≅ transportLevel X B e n :=
  ObjectProperty.isoMk _ ((X.obj n).obj.isoCopyObj _ _)

/-- Equip the types `B n U` with the simplicial sheaf structure of `X`. -/
def transport : SimplicialObject (Sheaf testTopology (Type u)) :=
  X.copyObj (transportLevel X B e) (transportLevelIso X B e)

/-- The given equivalences assemble into a simplicial isomorphism. -/
def transportIso : transport X B e ≅ X :=
  (X.isoCopyObj (transportLevel X B e) (transportLevelIso X B e)).symm

theorem transport_obj (n : ℕ) (U : TestOpen) :
    ((transport X B e).obj (op ⦋n⦌)).obj.obj (op U) = B n U := rfl

theorem transportIso_hom_apply (n : ℕ) (U : TestOpen) (x : B n U) :
    ((transportIso X B e).hom.app (op ⦋n⦌)).hom.app (op U) x = e n U x := rfl

theorem transportIso_inv_apply (n : ℕ) (U : TestOpen)
    (x : (X.obj (op ⦋n⦌)).obj.obj (op U)) :
    ((transportIso X B e).inv.app (op ⦋n⦌)).hom.app (op U) x = (e n U).symm x := rfl

theorem transport_parameter_apply (n : ℕ) {U V : TestOpen} (f : V ⟶ U) (x : B n U) :
    ((transport X B e).obj (op ⦋n⦌)).obj.map f.op x =
      (e n V).symm ((X.obj (op ⦋n⦌)).obj.map f.op (e n U x)) := rfl

theorem transport_simplex_apply {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (U : TestOpen) (x : B n U) :
    ((transport X B e).map α.op).hom.app (op U) x =
      (e m U).symm ((X.map α.op).hom.app (op U) (e n U x)) := rfl

theorem transport_parameter_naturality (n : ℕ) {U V : TestOpen} (f : V ⟶ U) (x : B n U) :
    e n V (((transport X B e).obj (op ⦋n⦌)).obj.map f.op x) =
      (X.obj (op ⦋n⦌)).obj.map f.op (e n U x) :=
  (e n V).apply_symm_apply _

theorem transport_simplex_naturality {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (U : TestOpen) (x : B n U) :
    e m U (((transport X B e).map α.op).hom.app (op U) x) =
      (X.map α.op).hom.app (op U) (e n U x) :=
  (e m U).apply_symm_apply _

end GlobalResolutions.Kernel.Bar.TestOpen
