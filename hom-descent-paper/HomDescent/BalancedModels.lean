module

public import HomDescent.Balanced

/-!
# Balanced scalar extension of free modules and summands

For a free module the completed generator tensor already represents the
balanced bilinear maps. For a summand, project on the smooth side before
applying the ambient universal property and restrict the resulting operator
to the completed summand.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe u v w

variable {A K : Type*} [Ring A] [Algebra ℂ A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K] {π : A →ₐ[ℂ] K}
  {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]

namespace BaseChange

variable [TopologicalSpace A] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B : Type v} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {P : Projective.{u,v,w} V B} (G : BaseChange π P M)
  (action : K →ₐ[ℂ] (P.X →L[ℂ] P.X))
  (regular : ∀ α γ b, action α (P.tmul (G.e γ) b) = P.tmul (G.e (α * γ)) b)

include regular in
/-- The regular action on the projected vectors is the balanced tensor map. -/
theorem action_project (α : K) (x : M) : action α (G.project x) = G.beta α x := by
  have h : (action α).comp G.project = G.beta α := by
    apply ContinuousLinearMap.ext_on G.dense
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change action α (G.project (G.tmul a b)) = G.beta α (G.tmul a b)
    rw [G.project_tmul, regular, G.beta_tmul]
  exact DFunLike.congr_fun h x

/-- The free realization on the completed projective tensor of the coefficient and fiber. -/
def balancedExtension : BalancedExtension π G.act action where
  model := { Y := P.X, equiv := ContinuousLinearEquiv.refl ℂ P.X }
  vector := G.project
  joint := by
    simp_rw [G.action_project action regular]
    exact G.beta_continuous
  equivariant a x := by
    have h := G.beta_balance 1 a x
    rw [one_mul, ← G.action_project action regular, ← G.action_project action regular,
      map_one, one_apply_eq_self] at h
    exact h.symm
  span := by
    simp_rw [G.action_project action regular]
    exact G.beta_dense
  universal := by
    intro Z _ _ _ f joint balance
    simp_rw [G.action_project action regular]
    exact G.universal f ⟨joint, balance⟩

@[simp] theorem balancedExtension_vector (x : M) :
    (G.balancedExtension action regular).vector x = G.project x := rfl

theorem balancedExtension_tmul (α : K) (a : A) (b : B) :
    action α ((G.balancedExtension action regular).vector (G.tmul a b)) =
      P.tmul (G.e (α * π a)) b := by
  rw [G.balancedExtension_vector, G.action_project action regular, G.beta_tmul]

end BaseChange

section Retracts

variable {R X Y : Type*} [Ring R] [Algebra ℂ R]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousConstSMul ℂ Y]

/-- A continuous splitting of left modules, with the summand listed first. -/
structure EquivariantRetract (small : R →ₐ[ℂ] (X →L[ℂ] X)) (large : R →ₐ[ℂ] (Y →L[ℂ] Y)) where
  incl : X →L[ℂ] Y
  retr : Y →L[ℂ] X
  split : ∀ x, retr (incl x) = x
  incl_act : ∀ a x, incl (small a x) = large a (incl x)
  retr_act : ∀ a y, retr (large a y) = small a (retr y)

def EquivariantRetract.ofEquiv (small : R →ₐ[ℂ] (X →L[ℂ] X)) (large : R →ₐ[ℂ] (Y →L[ℂ] Y))
    (e : Y ≃L[ℂ] X) (he : ∀ a y, e (large a y) = small a (e y)) :
    EquivariantRetract small large where
  incl := e.symm.toContinuousLinearMap
  retr := e.toContinuousLinearMap
  split := e.apply_symm_apply
  incl_act a x := by
    change e.symm (small a x) = large a (e.symm x)
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  retr_act := he

end Retracts

namespace BalancedExtension

variable {L J : Type w}
  [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L]
  [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]
  [IsTopologicalAddGroup J] [ContinuousConstSMul ℂ J]
  {act : A →ₐ[ℂ] (M →L[ℂ] M)} {act' : K →ₐ[ℂ] (L →L[ℂ] L)}
  (E : BalancedExtension π act act')

section Summand

variable {N : Type*} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
  {small : A →ₐ[ℂ] (N →L[ℂ] N)} {small' : K →ₐ[ℂ] (J →L[ℂ] J)}
  (s : EquivariantRetract small act) (t : EquivariantRetract small' act')
  (model : BanachModel J)
  (commute : ∀ x, E.vector (s.incl (s.retr x)) = t.incl (t.retr (E.vector x)))

include commute in
theorem summand_span :
    Dense (Submodule.span ℂ (Set.range fun p : K × N ↦
      small' p.1 (t.retr (E.vector (s.incl p.2)))) : Set J) := by
  have surj : Function.Surjective t.retr := fun y ↦ ⟨t.incl y, t.split y⟩
  refine surj.denseRange.dense_of_mapsTo t.retr.continuous E.span ?_
  apply Submodule.mapsTo_span (f := t.retr.toLinearMap)
  rintro _ ⟨⟨α, x⟩, rfl⟩
  refine ⟨(α, s.retr x), ?_⟩
  change small' α (t.retr (E.vector (s.incl (s.retr x)))) = t.retr (act' α (E.vector x))
  rw [commute, t.split, t.retr_act]

/-- A commuting square for the two idempotents suffices for split scalar extension. -/
def summand : BalancedExtension π small small' where
  model := model
  vector := t.retr.comp (E.vector.comp s.incl)
  joint := by
    have h : Continuous fun p : K × N ↦ t.retr (act' p.1 (E.vector (s.incl p.2))) :=
      t.retr.continuous.comp (E.joint.comp
        (continuous_fst.prodMk (s.incl.continuous.comp continuous_snd)))
    simp_rw [t.retr_act] at h
    exact h
  equivariant a x := by
    change t.retr (E.vector (s.incl (small a x))) = small' (π a) (t.retr (E.vector (s.incl x)))
    rw [s.incl_act, E.equivariant, t.retr_act]
  span := E.summand_span s t commute
  universal := by
    intro Z _ _ _ f joint balance
    let g : K →ₗ[ℂ] M →ₗ[ℂ] Z := f.compl₂ s.retr.toLinearMap
    have hj : Continuous (fun p : K × M ↦ g p.1 p.2) :=
      joint.comp (continuous_fst.prodMk (s.retr.continuous.comp continuous_snd))
    have hb (α a x) : g (α * π a) x = g α (act a x) := by
      change f (α * π a) (s.retr x) = f α (s.retr (act a x))
      rw [balance, s.retr_act]
    obtain ⟨T, hT⟩ := (E.universal g hj hb).exists
    have h (α : K) (x : N) :
        T (t.incl (small' α (t.retr (E.vector (s.incl x))))) = f α x := by
      rw [t.incl_act, ← commute (s.incl x), s.split, hT]
      change f α (s.retr (s.incl x)) = f α x
      rw [s.split]
    refine ⟨T.comp t.incl, h, ?_⟩
    intro U hU
    apply ContinuousLinearMap.ext_on (E.summand_span s t commute)
    rintro _ ⟨⟨α, x⟩, rfl⟩
    exact (hU α x).trans (h α x).symm

@[simp] theorem summand_vector (x : N) :
    (E.summand s t model commute).vector x = t.retr (E.vector (s.incl x)) := rfl

theorem summand_incl (x : N) :
    t.incl ((E.summand s t model commute).vector x) = E.vector (s.incl x) := by
  rw [summand_vector, ← commute, s.split]

theorem summand_retr (x : M) :
    (E.summand s t model commute).vector (s.retr x) = t.retr (E.vector x) := by
  rw [summand_vector, commute, t.split]

end Summand

variable (newAct : K →ₐ[ℂ] (J →L[ℂ] J)) (e : L ≃L[ℂ] J)
  (he : ∀ α y, e (act' α y) = newAct α (e y))

/-- Transport the completed realization along an equivariant topological linear equivalence. -/
def transport : BalancedExtension π act newAct :=
  E.summand (EquivariantRetract.ofEquiv act act (ContinuousLinearEquiv.refl ℂ M)
    (fun _ _ ↦ rfl)) (EquivariantRetract.ofEquiv newAct act' e he)
    { Y := E.model.Y, equiv := e.symm.trans E.model.equiv }
    (fun x ↦ (e.symm_apply_apply (E.vector x)).symm)

@[simp] theorem transport_vector (x : M) :
    (E.transport newAct e he).vector x = e (E.vector x) := rfl

end BalancedExtension
end HomDescent
