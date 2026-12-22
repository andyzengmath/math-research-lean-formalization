module

public import CohesiveK.Morita

/-!
# The regular right module as a dg generator

The endomorphisms of the rank-one free module are left multiplications
by elements of A. Evaluation at 1 identifies Hom from this object to X
with X, respecting the grading, action and differential.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] (B : Dga k A)

/-- The regular right dg module, in the smaller family of §2.4. -/
abbrev rankOne : Space B := B.twists (Twisted.unit B)

def line : A ≃ₗ[k] B.rankOne.V :=
  let e : A ≃ₗ[k] (Unit → A) :=
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  e.trans (Twisted.unit B).coordinate

theorem line_degree (n : ℤ) (a : A) : B.line a ∈ B.rankOne.part n ↔ a ∈ B.part n := by
  refine ((Twisted.unit B).coordinate_degree n (fun _ ↦ a)).trans ?_
  change (∀ _ : Unit, a ∈ B.part (n - 0)) ↔ _
  simp

theorem line_act (a b : A) : B.line (a * b) = B.rankOne.right b (B.line a) := rfl

theorem line_d (a : A) : B.rankOne.D (B.line a) = B.line (B.d a) := by
  let T := Twisted.unit B
  exact (T.transported_apply (fun _ ↦ a)).trans
    (congrArg T.coordinate (funext (B.unit_d (fun _ ↦ a))))

theorem d_one : B.d 1 = 0 := by
  have h := B.leibniz 0 1 (SetLike.one_mem_graded B.part) 1
  rw [one_mul, mul_one, one_mul, zpow_zero, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem line_one : B.line 1 ∈ B.rankOne.part 0 :=
  (B.line_degree 0 1).mpr (SetLike.one_mem_graded B.part)

theorem coords_mem (n : ℤ) (y : B.rankOne.V) (hy : y ∈ B.rankOne.part n) :
    B.line.symm y ∈ B.part n :=
  (B.line_degree n _).mp (by rwa [LinearEquiv.apply_symm_apply])

/-- A vector specifies a homogeneous right-linear map out of the regular object. -/
def fromVector (X : Space B) (i j : ℤ) (x : X.part (j - i)) : B.rankOne.hom X i j := by
  let f : B.rankOne.V →ₗ[k] X.V :=
    { toFun y := X.right (B.line.symm y) x.val
      map_add' y z := by rw [map_add, X.add_act]
      map_smul' c y := by
        rw [map_smul, Algebra.smul_def, X.mul_act, X.scalars, map_smul]
        rfl }
  refine ⟨f, fun n y hy ↦ ?_, fun a y ↦ ?_⟩
  · rw [add_comm]
    exact X.graded _ _ _ _ x.property (B.coords_mem n y hy)
  · obtain ⟨b, rfl⟩ := B.line.surjective y
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← B.line_act, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, X.mul_act]

def regularHom (X : Space B) (i j : ℤ) : B.rankOne.hom X i j ≃ₗ[k] X.part (j - i) where
  toFun f := ⟨f.val (B.line 1), by simpa using f.property.1 0 _ B.line_one⟩
  invFun := B.fromVector X i j
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨a, rfl⟩ := B.line.surjective y
    change X.right (B.line.symm (B.line a)) (f.val (B.line 1)) = f.val (B.line a)
    rw [LinearEquiv.symm_apply_apply, ← f.property.2, ← B.line_act, one_mul]
  right_inv x := by
    apply Subtype.ext
    change X.right (B.line.symm (B.line 1)) x.val = x.val
    rw [LinearEquiv.symm_apply_apply, X.unit]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identification of the endomorphism spaces with the pieces of A. -/
def endIso (i j : ℤ) : B.rankOne.hom B.rankOne i j ≃ₗ[k] B.part (j - i) :=
  let e : B.rankOne.part (j - i) ≃ₗ[k] B.part (j - i) :=
    { toFun y := ⟨B.line.symm y.val, B.coords_mem _ y.val y.property⟩
      invFun x := ⟨B.line x.val, (B.line_degree _ _).mpr x.property⟩
      left_inv y := Subtype.ext (B.line.apply_symm_apply y.val)
      right_inv x := Subtype.ext (B.line.symm_apply_apply x.val)
      map_add' _ _ := Subtype.ext (map_add B.line.symm _ _)
      map_smul' _ _ := Subtype.ext (map_smul B.line.symm _ _) }
  (B.regularHom B.rankOne i j).trans e

variable {B} {X : Space B} {n i j : ℤ}

theorem regularHom_d (f : B.rankOne.hom X i j) :
    (B.regularHom X i (j + 1) (Space.delta f)).val = X.D (B.regularHom X i j f).val := by
  change (Space.delta f).val (B.line 1) = X.D (f.val (B.line 1))
  rw [Space.delta_apply, B.line_d, B.d_one, map_zero, map_zero, smul_zero, sub_zero]

theorem regularHom_act (a : B.rankOne.hom B.rankOne i j) (f : B.rankOne.hom X n i) :
    (B.regularHom X n j (Space.comp a f)).val =
      X.right (B.endIso i j a).val (B.regularHom X n i f).val := by
  change f.val (a.val (B.line 1)) =
    X.right (B.line.symm (a.val (B.line 1))) (f.val (B.line 1))
  rw [← f.property.2, ← B.line_act, one_mul, LinearEquiv.apply_symm_apply]

theorem end_id (B : Dga k A) (i : ℤ) : (B.endIso i i (B.rankOne.ident i)).val = 1 :=
  B.line.symm_apply_apply 1

theorem end_mul (a : B.rankOne.hom B.rankOne i j) (b : B.rankOne.hom B.rankOne n i) :
    (B.endIso n j (Space.comp a b)).val = (B.endIso n i b).val * (B.endIso i j a).val := by
  apply B.line.injective
  change B.line (B.line.symm (B.regularHom B.rankOne n j (Space.comp a b)).val) =
    B.line (B.line.symm (B.regularHom B.rankOne n i b).val * (B.endIso i j a).val)
  rw [LinearEquiv.apply_symm_apply, regularHom_act, B.line_act, LinearEquiv.apply_symm_apply]

theorem end_d (a : B.rankOne.hom B.rankOne i j) :
    (B.endIso i (j + 1) (Space.delta a)).val = B.d (B.endIso i j a).val := by
  apply B.line.injective
  change B.line (B.line.symm (B.regularHom B.rankOne i (j + 1) (Space.delta a)).val) =
    B.line (B.d (B.line.symm (B.regularHom B.rankOne i j a).val))
  rw [LinearEquiv.apply_symm_apply, regularHom_d, ← B.line_d, LinearEquiv.apply_symm_apply]

end CohesiveK.Dga
