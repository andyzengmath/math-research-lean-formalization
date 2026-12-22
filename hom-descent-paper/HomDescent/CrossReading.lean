module

public import HomDescent.BlockProjector
public import HomDescent.LinearCorner
public import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# Changing free presentations in generator coordinates

The two fixed maps between the ambient modules go in opposite directions.
At a common coefficient level the balanced universal property extends each
map. Composition with these bounded maps, followed by restriction to the
new generators, is continuous on the total block space.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe w

namespace CoefficientProjection

variable {A K J : Type*}
  [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  [Ring J] [Algebra ℂ J] [TopologicalSpace J]
  {D : Curved.Coefficients A} {D₁ : Curved.Coefficients K} {D₂ : Curved.Coefficients J}

/-- Two models of a coefficient level identify the images of smooth coefficients. -/
def Identified (p : CoefficientProjection D D₁) (q : CoefficientProjection D D₂) : Prop :=
  ∃ e : K ≃A[ℂ] J, ∀ a, e (p.coeff a) = q.coeff a

theorem Identified.refl (p : CoefficientProjection D D₁) : p.Identified p :=
  ⟨ContinuousAlgEquiv.refl ℂ K, fun _ ↦ rfl⟩

variable {p : CoefficientProjection D D₁} {q : CoefficientProjection D D₂}

theorem Identified.symm (h : p.Identified q) : q.Identified p := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun a ↦ by rw [← he, e.symm_apply_apply]⟩

variable {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
  {L R : Type w}
  [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L]
  [AddCommGroup R] [Module ℂ R] [TopologicalSpace R]
  [IsTopologicalAddGroup R] [ContinuousConstSMul ℂ R]
  {X : Curved.Connection D M} {Y : Curved.Connection D N}
  {X' : Curved.Connection D₁ L} {Y' : Curved.Connection D₂ R}

/-- Pull the signed tensor formula back along the coefficient identification.
The lift agrees with the smooth map on every projected vector. -/
theorem Identified.extend (h : p.Identified q) (E : GradedExtension p.coeff X X')
    (F : GradedExtension q.coeff Y Y') {i : ℤ} (f : X.hom Y i) :
    ∃ T : L →L[ℂ] R, ∀ x, T (E.vector x) = F.vector (f.val x) := by
  obtain ⟨e, he⟩ := h
  let b := (F.signedForm f).comp e.toAlgEquiv.toLinearEquiv.toLinearMap
  have joint : Continuous fun z : K × M ↦ b z.1 z.2 :=
    (F.signedForm_joint f).comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  have balance (α : K) (a : A) (x : M) :
      b (α * p.coeff a) x = b α (X.act a x) := by
    change F.signedForm f (e (α * p.coeff a)) x = F.signedForm f (e α) (X.act a x)
    rw [map_mul e, he, F.signedForm_balance q.grade]
  obtain ⟨T, ht⟩ := E.toBalancedExtension.lift_exists F.model b joint balance
  refine ⟨T, fun x ↦ ?_⟩
  have hv := ht 1 x
  change T (X'.act 1 (E.vector x)) = Y'.act (D₂.twist i (e 1)) (F.vector (f.val x)) at hv
  rw [map_one e, D₂.twist_grade i D₂.one_grade, mul_zero, zpow_zero, one_smul,
    map_one X'.act, map_one Y'.act, one_apply_eq_self, one_apply_eq_self] at hv
  exact hv

end CoefficientProjection

namespace HomCoordinates.LinearCorner

variable {Obj : Type*} {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {S : HomCoordinates Obj D} {U V U₁ V₁ U₂ V₂ : Obj}
  (C : S.LinearCorner U V U₁ V₁) (B : S.LinearCorner U V U₂ V₂)

/-- The map from the second ambient source to the first. -/
def crossSource : (S.conn U₂).hom (S.conn U₁) 0 :=
  ⟨C.source.incl.comp B.source.retr,
    (S.conn U₂).hom_comp (S.conn U) (S.conn U₁) C.source.incl_mem B.source.retr_mem⟩

/-- The map from the first ambient target to the second. -/
def crossTarget : (S.conn V₁).hom (S.conn V₂) 0 :=
  ⟨B.target.incl.comp C.target.retr,
    (S.conn V₁).hom_comp (S.conn V) (S.conn V₂) B.target.incl_mem C.target.retr_mem⟩

theorem eval_cross (f : S.E U₁ V₁) (x : S.Space U₂) :
    S.eval U₂ V₂ (B.incl (C.retr f)) x =
      (C.crossTarget B).val (S.eval U₁ V₁ f ((C.crossSource B).val x)) := by
  simp only [B.eval_incl, C.eval_retr, B.source.insert_apply, C.source.extract_apply,
    crossSource, crossTarget, ContinuousLinearMap.comp_apply]

end HomCoordinates.LinearCorner

namespace FreeTower

variable (W : FreeTower) (Z : FreeTower) (n m : ℕ)
  (s : Z.L.M m →L[ℂ] W.L.M n) (t : W.L.N n →L[ℂ] Z.L.N m)

/-- Compose the first operator with the fixed cross maps and read it on the
generators of the second presentation. -/
def crossReading : W.tower.X n →L[ℂ] Z.tower.X m :=
  let d : W.tower.X n →L[ℂ] (W.L.M n →L[ℂ] W.L.N n) :=
    ⟨W.operator n, W.operator_continuous n⟩
  let a := (s.comp (Z.X.gen m)).precomp (τ := RingHom.id ℂ) (W.L.N n)
  let p := (t.postcomp (σ := RingHom.id ℂ) Z.G.B).comp (a.comp d)
  ⟨(Z.ofReading m).comp p.toLinearMap, (Z.ofReading_continuous m).comp p.continuous⟩

theorem crossReading_generator (x : W.tower.X n) (b : Z.G.B) :
    Z.operator m (W.crossReading Z n m s t x) (Z.X.gen m b) =
      t (W.operator n x (s (Z.X.gen m b))) :=
  Z.ofReading_apply m (t.comp ((W.operator n x).comp (s.comp (Z.X.gen m)))) b

end FreeTower
end HomDescent
