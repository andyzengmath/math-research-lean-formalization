module

public import HomDescent.Generators

/-!
# Smooth Hom and its generators

Section 3 uses the generator coordinates to give smooth Hom its topology.
We identify the underlying vector spaces degree by degree. Joint continuity
of the target action gives the bilinear extension on the smooth completed
projective tensor, and density gives uniqueness.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Curved

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] {D : Coefficients A}
  {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]

/-- A smooth free presentation with the projective tensor property for target `N`. -/
structure SmoothGeneratorData (B : Type*) [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    (X : Connection D M) (Y : Connection D N) where
  fiber : ℤ → Submodule ℂ B
  tmul : A →ₗ[ℂ] B →ₗ[ℂ] M
  tmul_joint : Continuous fun p : A × B ↦ tmul p.1 p.2
  dense : Dense (Submodule.span ℂ (Set.range fun p : A × B ↦ tmul p.1 p.2) : Set M)
  lift : ∀ f : A →ₗ[ℂ] B →ₗ[ℂ] N, Continuous (fun p : A × B ↦ f p.1 p.2) →
    ∃ T : M →L[ℂ] N, ∀ a b, T (tmul a b) = f a b
  regular : ∀ a c b, X.act a (tmul c b) = tmul (a * c) b
  source_grade : ∀ r, X.grade r = (Submodule.span ℂ
    {z : M | ∃ q h : ℤ, q + h = r ∧ ∃ a ∈ D.grade q, ∃ b ∈ fiber h,
      z = tmul a b}).topologicalClosure
  target_closed : ∀ r, IsClosed (Y.grade r : Set N)
  action_joint : Continuous fun p : A × N ↦ Y.act p.1 p.2

namespace SmoothGeneratorData

variable {B : Type*} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
  {X : Connection D M} {Y : Connection D N} (G : SmoothGeneratorData B X Y)

/-- Degree-`n` continuous maps from the fiber to the smooth target. -/
def maps (n : ℤ) : Submodule ℂ (B →L[ℂ] N) where
  carrier := {f | ∀ h b, b ∈ G.fiber h → f b ∈ Y.grade (h + n)}
  zero_mem' := fun h _ _ ↦ (Y.grade (h + n)).zero_mem
  add_mem' {_ _} hf hg h b hb := (Y.grade _).add_mem (hf h b hb) (hg h b hb)
  smul_mem' := fun c _ hf h b hb ↦ (Y.grade _).smul_mem c (hf h b hb)

/-- Continuous insertion of the generators. -/
def insert : B →L[ℂ] M := ⟨G.tmul 1, G.tmul_joint.comp (.prodMk_right 1)⟩

theorem insert_mem {h : ℤ} {b : B} (hb : b ∈ G.fiber h) : G.insert b ∈ X.grade h := by
  rw [G.source_grade]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨0, h, zero_add h, 1, D.one_grade, b, hb, rfl⟩

/-- Restrict a smooth graded map to `1 ⊗ B`. -/
def restrict (n : ℤ) : X.hom Y n →ₗ[ℂ] G.maps n where
  toFun F := ⟨F.val.comp G.insert, fun h _ hb ↦ F.property.1 h _ (G.insert_mem hb)⟩
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)

theorem restrict_apply (n : ℤ) (F : X.hom Y n) (b : B) :
    (G.restrict n F).val b = F.val (G.tmul 1 b) := rfl

/-- Signed linearity forces the value on a homogeneous pure tensor. -/
theorem hom_tmul (n : ℤ) (F : X.hom Y n) {q : ℤ} {a : A} (ha : a ∈ D.grade q) (b : B) :
    F.val (G.tmul a b) = (-1 : ℂ) ^ (n * q) • Y.act a ((G.restrict n F).val b) := by
  have h := F.property.2 q a ha (G.tmul 1 b)
  rw [G.regular, mul_one] at h
  exact h

variable [T2Space N]

/-- Equality on generators propagates first to pure tensors and then to their closed span. -/
theorem restrict_injective (n : ℤ) : Function.Injective (G.restrict n) := by
  intro F H he
  apply Subtype.ext
  apply ContinuousLinearMap.ext_on G.dense
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have ha : a ∈ ⨆ q, D.grade q := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade (motive := fun a ↦
    F.val (G.tmul a b) = H.val (G.tmul a b)) ha ?_ ?_ ?_
  · intro q x hx
    rw [G.hom_tmul n F hx, G.hom_tmul n H hx, he]
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem lift_mem (n : ℤ) (f : G.maps n) {T : M →L[ℂ] N}
    (ht : ∀ a b, T (G.tmul a b) = Y.act (D.twist n a) (f.val b)) :
    T ∈ X.hom Y n := by
  constructor
  · intro r z hz
    have h : X.grade r ≤ (Y.grade (r + n)).comap T.toLinearMap := by
      rw [G.source_grade]
      refine Submodule.topologicalClosure_minimal _ ?_ ?_
      · apply Submodule.span_le.mpr
        rintro _ ⟨q, h, rfl, a, ha, b, hb, rfl⟩
        change T (G.tmul a b) ∈ Y.grade (q + h + n)
        rw [ht, D.twist_grade n ha, map_smul, smul_apply, add_assoc]
        exact (Y.grade _).smul_mem _ (Y.act_grade ha (f.property h b hb))
      · exact (G.target_closed _).preimage T.continuous
    exact h hz
  · intro q a ha z
    have h : T.comp (X.act a) = (-1 : ℂ) ^ (n * q) • (Y.act a).comp T := by
      apply ContinuousLinearMap.ext_on G.dense
      rintro _ ⟨⟨c, b⟩, rfl⟩
      change T (X.act a (G.tmul c b)) = (-1 : ℂ) ^ (n * q) • Y.act a (T (G.tmul c b))
      rw [G.regular, ht, ht, D.twist_mul, D.twist_grade n ha, map_mul Y.act,
        map_smul Y.act, mul_apply_eq_comp, smul_apply]
    exact DFunLike.congr_fun h z

/-- Lift the jointly continuous signed action on the coefficient and fiber variables. -/
theorem restrict_surjective (n : ℤ) : Function.Surjective (G.restrict n) := by
  intro f
  let u : A →ₗ[ℂ] B →ₗ[ℂ] N :=
    LinearMap.mk₂ ℂ (fun a b ↦ Y.act (D.twist n a) (f.val b))
      (by intros; simp only [map_add, add_apply])
      (by intros; simp only [map_smul, smul_apply])
      (by intros; simp only [map_add])
      (by intros; simp only [map_smul])
  have hu : Continuous fun p : A × B ↦ u p.1 p.2 :=
    G.action_joint.comp (((D.twist n).continuous.comp continuous_fst).prodMk
      (f.val.continuous.comp continuous_snd))
  obtain ⟨T, ht⟩ := G.lift u hu
  change ∀ a b, T (G.tmul a b) = Y.act (D.twist n a) (f.val b) at ht
  refine ⟨⟨T, G.lift_mem n f ht⟩, ?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro b
  change T (G.tmul 1 b) = f.val b
  rw [ht, D.twist_grade n D.one_grade, mul_zero, zpow_zero, one_smul, map_one, one_apply_eq_self]

theorem restrict_bijective (n : ℤ) : Function.Bijective (G.restrict n) :=
  ⟨G.restrict_injective n, G.restrict_surjective n⟩

/-- The smooth version of the generator identification in Section 3. -/
def equiv (n : ℤ) : X.hom Y n ≃ₗ[ℂ] G.maps n :=
  LinearEquiv.ofBijective (G.restrict n) (G.restrict_bijective n)

theorem equiv_apply (n : ℤ) (F : X.hom Y n) (b : B) :
    (G.equiv n F).val b = F.val (G.tmul 1 b) := rfl

theorem equiv_symm_tmul (n : ℤ) (f : G.maps n) {q : ℤ} {a : A} (ha : a ∈ D.grade q) (b : B) :
    ((G.equiv n).symm f).val (G.tmul a b) = (-1 : ℂ) ^ (n * q) • Y.act a (f.val b) := by
  have h : G.restrict n ((G.equiv n).symm f) = f := (G.equiv n).apply_symm_apply f
  rw [G.hom_tmul n _ ha, h]

end SmoothGeneratorData
end HomDescent.Curved
