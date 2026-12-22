module

public import HomDescent.CurvedHom
public import HomDescent.Projective

/-!
# Restriction of graded Hom to the generators

At a fixed level of Section 3, `e` presents the coefficient space in normed
coordinates. The free module has the regular action and the closed span grading
on its completed projective tensor. The target has closed homogeneous pieces
and a bounded bilinear action. Its completeness allows the projective lift.
Restriction and extension are continuous for the operator norms.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Curved

universe a u v w

variable {A : Type a} [Ring A] [Algebra ℂ A] [TopologicalSpace A]

namespace Coefficients

variable (D : Coefficients A)

/-- The coefficient sign character for extension in degree `n`. -/
def twist (n : ℤ) : A →L[ℂ] A :=
  if Even n then ContinuousLinearMap.id ℂ A else D.parityEquiv.toContinuousLinearMap

theorem twist_mul (n : ℤ) (x y : A) : D.twist n (x * y) = D.twist n x * D.twist n y := by
  unfold twist
  split
  · rfl
  · exact map_mul D.parity x y

theorem twist_grade (n : ℤ) {q : ℤ} {x : A} (hx : x ∈ D.grade q) :
    D.twist n x = (-1 : ℂ) ^ (n * q) • x := by
  rw [zpow_mul, neg_one_zpow_eq_ite]
  unfold twist
  split
  · simp only [ContinuousLinearMap.id_apply, one_zpow, one_smul]
  · exact D.sign q x hx

end Coefficients

variable {V : Type u} {B : Type v} {N : Type w}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup N] [NormedSpace ℂ N]
  {D : Coefficients A}

/-- A free presentation of the source and the bounded action on the target.
The projective tensor and target share a universe for the universal property. -/
structure GeneratorData (P : Projective.{u,v,w} V B) (X : Connection D P.X)
    (Y : Connection D N) where
  e : A ≃L[ℂ] V
  fiber : ℤ → Submodule ℂ B
  regular : ∀ x y b, X.act x (P.tmul (e y) b) = P.tmul (e (x * y)) b
  source_grade : ∀ r, X.grade r = (Submodule.span ℂ
    {z : P.X | ∃ q h : ℤ, q + h = r ∧ ∃ x ∈ D.grade q, ∃ b ∈ fiber h,
      z = P.tmul (e x) b}).topologicalClosure
  target_closed : ∀ r, IsClosed (Y.grade r : Set N)
  action : V →L[ℂ] N →L[ℂ] N
  action_eq : ∀ x, action (e x) = Y.act x

namespace GeneratorData

variable {P : Projective.{u,v,w} V B} {X : Connection D P.X} {Y : Connection D N}
  (G : GeneratorData P X Y)

/-- Continuous generator maps of degree `n` into the total target. -/
def maps (n : ℤ) : Submodule ℂ (B →L[ℂ] N) where
  carrier := {f | ∀ h b, b ∈ G.fiber h → f b ∈ Y.grade (h + n)}
  zero_mem' := fun h _ _ ↦ (Y.grade (h + n)).zero_mem
  add_mem' {_ _} hf hg h b hb := (Y.grade _).add_mem (hf h b hb) (hg h b hb)
  smul_mem' := fun c _ hf h b hb ↦ (Y.grade _).smul_mem c (hf h b hb)

theorem tmul_mem {q h : ℤ} {x : A} {b : B} (hx : x ∈ D.grade q) (hb : b ∈ G.fiber h) :
    P.tmul (G.e x) b ∈ X.grade (q + h) := by
  rw [G.source_grade]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨q, h, rfl, x, hx, b, hb, rfl⟩

/-- Evaluate at `1 ⊗ b`. -/
def restrictL : (P.X →L[ℂ] N) →L[ℂ] B →L[ℂ] N :=
  (ContinuousLinearMap.compL ℂ B P.X N).flip (P.tmul (G.e 1))

theorem restrictL_apply (f : P.X →L[ℂ] N) (b : B) :
    G.restrictL f b = f (P.tmul (G.e 1) b) := rfl

theorem restrict_mem {n : ℤ} {f : P.X →L[ℂ] N} (hf : f ∈ X.hom Y n) :
    G.restrictL f ∈ G.maps n := by
  intro h b hb
  rw [G.restrictL_apply]
  apply hf.1 h
  simpa only [zero_add] using G.tmul_mem D.one_grade hb

/-- Restriction as a continuous linear map between the homogeneous subspaces. -/
def restrict (n : ℤ) : X.hom Y n →L[ℂ] G.maps n :=
  (G.restrictL.domRestrict (X.hom Y n)).codRestrict (G.maps n)
    fun f ↦ G.restrict_mem f.property

/-- Insert the parity character before applying the target action. -/
def signedAction (n : ℤ) : V →L[ℂ] N →L[ℂ] N :=
  G.action.comp (G.e.toContinuousLinearMap.comp
    ((D.twist n).comp G.e.symm.toContinuousLinearMap))

variable [CompleteSpace N]

/-- Lift the bounded bilinear extension, continuously in the generator map. -/
def extendL (n : ℤ) : (B →L[ℂ] N) →L[ℂ] P.X →L[ℂ] N :=
  (P.liftL N).comp (ContinuousLinearMap.precompR B (G.signedAction n)).flip

theorem extendL_tmul (n : ℤ) (f : B →L[ℂ] N) (x : A) (b : B) :
    G.extendL n f (P.tmul (G.e x) b) = Y.act (D.twist n x) (f b) := by
  change P.lift ((ContinuousLinearMap.precompR B (G.signedAction n)).flip f)
    (P.tmul (G.e x) b) = _
  rw [P.lift_tmul]
  change G.action (G.e (D.twist n (G.e.symm (G.e x)))) (f b) = _
  rw [G.e.symm_apply_apply, G.action_eq]

theorem extendL_homogeneous (n : ℤ) (f : B →L[ℂ] N) {q : ℤ} {x : A}
    (hx : x ∈ D.grade q) (b : B) :
    G.extendL n f (P.tmul (G.e x) b) = (-1 : ℂ) ^ (n * q) • Y.act x (f b) := by
  rw [G.extendL_tmul, D.twist_grade n hx, map_smul, smul_apply]

/-- The pure-tensor formula maps each closed source grade to the shifted target grade. -/
theorem extend_grade {n : ℤ} {f : B →L[ℂ] N} (hf : f ∈ G.maps n) (r : ℤ) :
    X.grade r ≤ (Y.grade (r + n)).comap (G.extendL n f).toLinearMap := by
  rw [G.source_grade]
  refine Submodule.topologicalClosure_minimal _ ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, h, rfl, x, hx, b, hb, rfl⟩
    change G.extendL n f (P.tmul (G.e x) b) ∈ Y.grade (q + h + n)
    rw [G.extendL_homogeneous n f hx, add_assoc]
    exact (Y.grade _).smul_mem _ (Y.act_grade hx (hf h b hb))
  · exact (G.target_closed _).preimage (G.extendL n f).continuous

/-- Signed linearity on all tensors follows from the regular action and density. -/
theorem extend_act (n : ℤ) (f : B →L[ℂ] N) {q : ℤ} {x : A} (hx : x ∈ D.grade q) (z : P.X) :
    G.extendL n f (X.act x z) = (-1 : ℂ) ^ (n * q) • Y.act x (G.extendL n f z) := by
  have h : (G.extendL n f).comp (X.act x) =
      (-1 : ℂ) ^ (n * q) • (Y.act x).comp (G.extendL n f) := by
    apply P.hom_ext
    intro v b
    obtain ⟨y, rfl⟩ := G.e.surjective v
    change G.extendL n f (X.act x (P.tmul (G.e y) b)) =
      (-1 : ℂ) ^ (n * q) • Y.act x (G.extendL n f (P.tmul (G.e y) b))
    rw [G.regular, G.extendL_tmul, G.extendL_tmul, D.twist_mul, D.twist_grade n hx,
      map_mul Y.act, map_smul Y.act, mul_apply_eq_comp, smul_apply]
  exact DFunLike.congr_fun h z

theorem extend_mem {n : ℤ} {f : B →L[ℂ] N} (hf : f ∈ G.maps n) :
    G.extendL n f ∈ X.hom Y n :=
  ⟨fun r _ hz ↦ G.extend_grade hf r hz, fun _ _ hx z ↦ G.extend_act n f hx z⟩

def extend (n : ℤ) : G.maps n →L[ℂ] X.hom Y n :=
  ((G.extendL n).domRestrict (G.maps n)).codRestrict (X.hom Y n)
    fun f ↦ G.extend_mem f.property

theorem restrict_extend (n : ℤ) (f : B →L[ℂ] N) : G.restrictL (G.extendL n f) = f := by
  apply ContinuousLinearMap.ext
  intro b
  rw [G.restrictL_apply, G.extendL_homogeneous n f D.one_grade, mul_zero, zpow_zero,
    one_smul, map_one, one_apply_eq_self]

/-- Homogeneous coefficients span the algebra. Pure tensors then determine the operator. -/
theorem extend_restrict {n : ℤ} {f : P.X →L[ℂ] N} (hf : f ∈ X.hom Y n) :
    G.extendL n (G.restrictL f) = f := by
  apply P.hom_ext
  intro v b
  obtain ⟨x, rfl⟩ := G.e.surjective v
  have hx : x ∈ ⨆ q, D.grade q := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade (motive := fun x ↦
    G.extendL n (G.restrictL f) (P.tmul (G.e x) b) = f (P.tmul (G.e x) b)) hx ?_ ?_ ?_
  · intro q y hy
    have h := hf.2 q y hy (P.tmul (G.e 1) b)
    rw [G.regular, mul_one] at h
    rw [G.extendL_homogeneous n _ hy, G.restrictL_apply, h]
  · simp only [map_zero, zero_apply]
  · intro x y hx hy
    simp only [map_add, add_apply, hx, hy]

/-- Equation (3.2) at a Banach level, with a continuous inverse on the operator spaces. -/
def equiv (n : ℤ) : X.hom Y n ≃L[ℂ] G.maps n :=
  ContinuousLinearEquiv.ofContinuousLinearMap (G.restrict n) (G.extend n)
    (ContinuousLinearMap.ext fun f ↦ Subtype.ext (G.restrict_extend n f.val))
    (ContinuousLinearMap.ext fun f ↦ Subtype.ext (G.extend_restrict f.property))

theorem equiv_apply (n : ℤ) (f : X.hom Y n) (b : B) :
    (G.equiv n f).val b = f.val (P.tmul (G.e 1) b) := rfl

theorem equiv_symm_tmul (n : ℤ) (f : G.maps n) {q : ℤ} {x : A} (hx : x ∈ D.grade q) (b : B) :
    ((G.equiv n).symm f).val (P.tmul (G.e x) b) =
      (-1 : ℂ) ^ (n * q) • Y.act x (f.val b) :=
  G.extendL_homogeneous n f.val hx b

end GeneratorData
end HomDescent.Curved
