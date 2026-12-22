module

public import HomDescent.RegularAction
public import HomDescent.SmoothLift

/-!
# Free scalar extension from the smooth tensor model

The map on vectors comes from the smooth tensor's universal property.
Only continuity of the coefficient homomorphism is needed for this step.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Shifted.DefiningProjections

universe ui ub uc ue us uv uw

variable {A : Shifted.{ui,ub,uc,ue,max us uc}} {i : A.I}
  {S : Type us} [Ring S] [Algebra ℂ S] [TopologicalSpace S]
  {p : ∀ r, S →ₗ[ℂ] A.E i r} (h : A.DefiningProjections i p)
  {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {π : S →ₐ[ℂ] K} (hπ : Continuous π)
  {V : Type uv} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : K ≃L[ℂ] V) (P : Projective.{uv,uc,uw} V (A.C i))

include h hπ in
/-- Tensoring a continuous coefficient projection with the identity on the fiber. -/
theorem project_exists :
    ∃! T : A.tensorCompletion i p →L[ℂ] P.X, ∀ a b,
      T (A.tensorPure i p a b) = P.tmul (e (π a)) b := by
  let f := P.tmul.toLinearMap₁₂.comp (e.toLinearEquiv.toLinearMap.comp π.toLinearMap)
  have hc : Continuous fun z : S × A.C i ↦ f z.1 z.2 :=
    (P.tmul.continuous.comp (e.continuous.comp
      (hπ.comp continuous_fst))).clm_apply continuous_snd
  exact h.lift f hc

/-- The vector projection out of the separated smooth tensor completion. -/
def project : A.tensorCompletion i p →L[ℂ] P.X :=
  (h.project_exists hπ e P).exists.choose

theorem project_pure (a : S) (b : A.C i) :
    h.project hπ e P (A.tensorPure i p a b) = P.tmul (e (π a)) b :=
  (h.project_exists hπ e P).exists.choose_spec a b

/-- When the coefficient projection is one of the defining projections,
the constructed operator agrees with that tensor coordinate. -/
theorem project_eq (r : ℕ) (j : A.E i r →L[ℂ] V) (hj : ∀ a, j (p r a) = e (π a))
    (Q : Projective.{uv,uc,max us uc} V (A.C i)) :
    h.project hπ e Q = ((A.tensor i r).map Q j).comp (A.tensorLevel i p r) := by
  apply (h.project_exists hπ e Q).unique
  · exact h.project_pure hπ e Q
  · intro a b
    rw [ContinuousLinearMap.comp_apply, h.level_pure, Projective.map_tmul, hj]

variable (mul : V →L[ℂ] V →L[ℂ] V) (mul_eq : ∀ α γ, mul (e α) (e γ) = e (α * γ))
  (act : S →ₐ[ℂ] (A.tensorCompletion i p →L[ℂ] A.tensorCompletion i p))
  (regular : ∀ a c b, act a (A.tensorPure i p c b) = A.tensorPure i p (a * c) b)

/-- Free base change with the actual smooth tensor and canonical vector map. -/
def baseChange : BaseChange π P (A.tensorCompletion i p) where
  e := e
  mul := mul
  mul_eq := mul_eq
  tmul := h.tmul
  dense := A.tensorPure_dense i p
  act := act
  regular := regular
  project := h.project hπ e P
  project_tmul := h.project_pure hπ e P

theorem baseChange_project (x : A.tensorCompletion i p) :
    (h.baseChange hπ e P mul mul_eq act regular).project x = h.project hπ e P x := rfl

variable {D : Curved.Coefficients S} {D' : Curved.Coefficients K}
  (q : CoefficientProjection D D') (hq : Continuous q.coeff)
  (X : Curved.Connection D (A.tensorCompletion i p))
  (fiber : ℤ → Submodule ℂ (A.C i))
  (action : ∀ a c b, X.act a (A.tensorPure i p c b) = A.tensorPure i p (a * c) b)
  (grades : ∀ r, X.grade r = (Submodule.span ℂ
    {x : A.tensorCompletion i p | ∃ m n : ℤ, m + n = r ∧ ∃ a ∈ D.grade m,
      ∃ b ∈ fiber n, x = A.tensorPure i p a b}).topologicalClosure)

/-- Starting with the smooth connection, derive the completed graded action,
balanced tensor and induced connection from the coefficient projection. -/
def freeModel : BalancedConnectionData q X
    ((h.baseChange hq e P mul mul_eq X.act action).regularRepresentation D' fiber) :=
  (h.baseChange hq e P mul mul_eq X.act action).freeConnectionData q X
    { fiber := fiber, act_eq := rfl, smooth := grades }

theorem freeModel_pure (a : S) (b : A.C i) :
    (h.freeModel e P mul mul_eq q hq X fiber action grades).vector (A.tensorPure i p a b) =
      P.tmul (e (q.coeff a)) b :=
  h.project_pure hq e P a b

theorem freeModel_curved (hX : X.IsCurved) :
    (h.freeModel e P mul mul_eq q hq X fiber action grades).connection.IsCurved :=
  (h.freeModel e P mul mul_eq q hq X fiber action grades).connection_curved hX

end HomDescent.Shifted.DefiningProjections
