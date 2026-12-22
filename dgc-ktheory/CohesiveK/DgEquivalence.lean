module

public import CohesiveK.DgExtension

/-!
# Equivalence on all right dg modules

The restricted extension is isomorphic to the original dg module by
the maps of the chosen splittings. The choices need no compatibility
with the inclusion of the smaller category.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf.Cover

open CategoryTheory

universe w u v a b

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type a} {J : Type b} {C : I → Space B} {ι : J → I}
  (R : Cover C ι) (F : Presheaf.{w} (C ∘ ι))

def inclusion (X : I) : R.fixedComplex F X ⟶ F.value (R.pick X) :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (R.fixed F X i).subtype) fun _ ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ R.fixed_d_apply F x)

/-- Restrict the extension and evaluate at the original objects. -/
def comparison : (R.extend F).restrict ι ⟶ F where
  app X := R.inclusion F (ι X) ≫ F.pull (R.localSplit X).inc
  natural {X Y i j} f x := by
    let r := R.localSplit X
    let s := R.localSplit Y
    change F.act (r.inc.atDegree j) (F.act (r.lift s f) x.val) =
      F.act f (F.act (s.inc.atDegree i) x.val)
    rw [F.assoc, r.inc_lift, F.assoc]

/-- Action of the projection with codomain restricted to the fixed subspace. -/
def insert (X : J) (i : ℤ) : (F.value X).X i →ₗ[k] R.fixed F (ι X) i := by
  let r := R.localSplit X
  refine (F.act (r.pr.atDegree i)).codRestrict _ ?_
  intro x
  change F.act (r.lift r (((C ∘ ι) X).ident i)) (F.act (r.pr.atDegree i) x) =
    F.act (r.pr.atDegree i) x
  rw [F.assoc, r.lift_pr, Space.comp_ident]

def comparisonInv : F ⟶ (R.extend F).restrict ι where
  app X :=
    CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (R.insert F X i)) fun i ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let p := (R.localSplit X).pr
      change F.act (p.atDegree (i + 1)) ((F.value X).d i (i + 1) x) =
        ((R.fixedComplex F (ι X)).d i (i + 1) (R.insert F X i x)).val
      rw [R.fixed_d_apply]
      exact congrArg (fun g ↦ g.hom x) ((F.pull p).comm i (i + 1)).symm
  natural {X Y i j} f x := by
    let r := R.localSplit X
    let s := R.localSplit Y
    apply Subtype.ext
    change F.act (r.pr.atDegree j) (F.act f x) =
      F.act (r.lift s f) (F.act (s.pr.atDegree i) x)
    rw [F.assoc, F.assoc, r.lift_pr]

def restrictExtendIso : (R.extend F).restrict ι ≅ F where
  hom := R.comparison F
  inv := R.comparisonInv F
  hom_inv_id := by
    apply hom_ext
    intro X i x
    let r := R.localSplit X
    apply Subtype.ext
    change F.act (r.pr.atDegree i) (F.act (r.inc.atDegree i) x.val) = x.val
    rw [F.assoc]
    exact x.property
  inv_hom_id := by
    apply hom_ext
    intro X i x
    let r := R.localSplit X
    change F.act (r.inc.atDegree i) (F.act (r.pr.atDegree i) x) = x
    rw [F.assoc, r.cancel, F.unit]

include R in
theorem equivalence : (restriction.{w} C ι).IsEquivalence where
  full := R.fullyFaithful.full
  faithful := R.fullyFaithful.faithful
  essSurj := ⟨fun G ↦ ⟨R.extend G, ⟨R.restrictExtendIso G⟩⟩⟩

end CohesiveK.Dga.Presheaf.Cover
