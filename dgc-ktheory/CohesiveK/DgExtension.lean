module

public import CohesiveK.DgRestriction

/-!
# Extending a dg module to the closed summands

At X, take the fixed subcomplex of the projector on the value at the
chosen larger object. Every lifted homogeneous map acts between these
subcomplexes. This also restores the unit law for the lifted action.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf.Cover

open CategoryTheory

universe w u v a b

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type a} {J : Type b} {C : I → Space B} {ι : J → I}
  (R : Cover C ι) (F : Presheaf.{w} (C ∘ ι)) {X Y Z : I} {i j l : ℤ}

/-- Act by the lifted map on the original complexes. -/
def lifted : (C X).hom (C Y) i j →ₗ[k]
    ((F.value (R.pick Y)).X i →ₗ[k] (F.value (R.pick X)).X j) :=
  (F.act (X := R.pick X) (Y := R.pick Y)).comp ((R.split X).lift (R.split Y))

theorem lifted_comp (f : (C X).hom (C Y) j l) (g : (C Y).hom (C Z) i j)
    (x : (F.value (R.pick Z)).X i) :
    R.lifted F f (R.lifted F g x) = R.lifted F (Space.comp f g) x := by
  simp only [lifted, LinearMap.comp_apply, F.assoc, Space.Split.lift_comp]

theorem lifted_d (f : (C X).hom (C Y) i j) (x : (F.value (R.pick Y)).X i) :
    (F.value (R.pick X)).d j (j + 1) (R.lifted F f x) =
      R.lifted F (Space.next f) ((F.value (R.pick Y)).d i (i + 1) x) +
        (-1 : k) ^ i • R.lifted F (Space.delta f) x := by
  simp only [lifted, LinearMap.comp_apply, F.leibniz, Space.Split.lift_next,
    Space.Split.lift_delta]

/-- Fixed vectors of the idempotent in cochain degree i. -/
def fixed (X : I) (i : ℤ) : Submodule k ((F.value (R.pick X)).X i) :=
  (R.lifted F ((C X).ident i)).eqLocus LinearMap.id

theorem d_fixed (x : (F.value (R.pick X)).X i) (hx : x ∈ R.fixed F X i) :
    (F.value (R.pick X)).d i (i + 1) x ∈ R.fixed F X (i + 1) := by
  change R.lifted F ((C X).ident i) x = x at hx
  have e := R.lifted_d F ((C X).ident i) x
  rw [hx, Space.delta_ident, map_zero, LinearMap.zero_apply, smul_zero, add_zero] at e
  exact e.symm

def fixedD (X : I) (i : ℤ) : R.fixed F X i →ₗ[k] R.fixed F X (i + 1) :=
  ((F.value (R.pick X)).d i (i + 1)).hom.restrict (R.d_fixed F)

/-- The image of the idempotent is a cochain complex. -/
abbrev fixedComplex (X : I) : CochainComplex (ModuleCat.{w} k) ℤ :=
  CochainComplex.of (fun i ↦ ModuleCat.of k (R.fixed F X i))
    (fun i ↦ ModuleCat.ofHom (R.fixedD F X i)) fun i ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have h := (F.value (R.pick X)).d_comp_d i (i + 1) (i + 1 + 1)
      exact congrArg (fun g ↦ g.hom x.val) h

theorem fixed_d_apply (x : R.fixed F X i) :
    ((R.fixedComplex F X).d i (i + 1) x).val =
      (F.value (R.pick X)).d i (i + 1) x.val := by
  simp only [fixedComplex, CochainComplex.of, CochainComplex.of_d]
  rfl

theorem lifted_mem (f : (C X).hom (C Y) i j) (x : (F.value (R.pick Y)).X i) :
    R.lifted F f x ∈ R.fixed F X j := by
  change R.lifted F ((C X).ident j) (R.lifted F f x) = _
  rw [R.lifted_comp, Space.ident_comp, LinearMap.id_apply]

def fixedAction : (C X).hom (C Y) i j →ₗ[k] (R.fixed F Y i →ₗ[k] R.fixed F X j) where
  toFun f := (R.lifted F f).restrict (fun x _ ↦ R.lifted_mem F f x)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_add (R.lifted F) f g) x.val
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_smul (R.lifted F) c f) x.val

theorem fixedAction_apply (f : (C X).hom (C Y) i j) (x : R.fixed F Y i) :
    (R.fixedAction F f x).val = R.lifted F f x.val := rfl

/-- The extension of an arbitrary right dg module to all closed summands. -/
def extend : Presheaf.{w} C where
  value := R.fixedComplex F
  act := R.fixedAction F
  unit _ _ x := Subtype.ext x.property
  assoc f g x := Subtype.ext (R.lifted_comp F f g x.val)
  leibniz {X Y i j} f x := by
    apply Subtype.ext
    change ((R.fixedComplex F X).d j (j + 1) (R.fixedAction F f x)).val =
      R.lifted F (Space.next f) (((R.fixedComplex F Y).d i (i + 1) x).val) +
        (-1 : k) ^ i • R.lifted F (Space.delta f) x.val
    rw [fixed_d_apply, fixedAction_apply, fixed_d_apply, R.lifted_d]

end CohesiveK.Dga.Presheaf.Cover
