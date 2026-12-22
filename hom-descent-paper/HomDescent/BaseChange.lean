module

public import HomDescent.Projective
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Free base change for completed balanced tensors

In Section 2 the smooth module `M` is a topological vector space. Its pure
tensors span a dense subspace. The shifted algebra `K` has normed coordinates
`e : K ≃L[ℂ] V` and bounded multiplication in those coordinates.
For a balanced bilinear map we require joint continuity on `K × M`. Restricting
to the generators gives a bounded bilinear map on `V × B`, to which the
projective tensor's universal property applies.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe a k u v w m

variable {A : Type a} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {K : Type k} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B : Type v} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Smooth pure tensors, the regular left action, and coefficient projection.
The map `tmul 1` is continuous insertion of the generators. -/
structure BaseChange (π : A →ₐ[ℂ] K) (P : Projective.{u,v,w} V B) (M : Type m)
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M] where
  e : K ≃L[ℂ] V
  mul : V →L[ℂ] V →L[ℂ] V
  mul_eq : ∀ α γ, mul (e α) (e γ) = e (α * γ)
  tmul : A →L[ℂ] B →L[ℂ] M
  dense : Dense (Submodule.span ℂ (Set.range fun p : A × B ↦ tmul p.1 p.2) : Set M)
  act : A →ₐ[ℂ] (M →L[ℂ] M)
  regular : ∀ a c b, act a (tmul c b) = tmul (a * c) b
  project : M →L[ℂ] P.X
  project_tmul : ∀ a b, project (tmul a b) = P.tmul (e (π a)) b

namespace BaseChange

variable {M : Type m} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  {π : A →ₐ[ℂ] K} {P : Projective.{u,v,w} V B} (G : BaseChange π P M)

/-- Multiply the projected coefficient on the left by `α`. -/
def beta : K →L[ℂ] M →L[ℂ] P.X :=
  (G.project.precomp (τ := RingHom.id ℂ) P.X).comp
    (((P.mapL P).comp G.mul).comp G.e.toContinuousLinearMap)

theorem beta_apply (α : K) (x : M) : G.beta α x = P.map P (G.mul (G.e α)) (G.project x) :=
  rfl

theorem beta_continuous : Continuous fun p : K × M ↦ G.beta p.1 p.2 := by
  have hmul : Continuous (fun p : K × M ↦ G.mul (G.e p.1)) :=
    G.mul.continuous.comp (G.e.continuous.comp continuous_fst)
  have hmap : Continuous (fun p : K × M ↦ P.mapL P (G.mul (G.e p.1))) :=
    (P.mapL P).continuous.comp hmul
  have hproject : Continuous (fun p : K × M ↦ G.project p.2) :=
    G.project.continuous.comp continuous_snd
  simp_rw [G.beta_apply, Projective.map]
  exact hmap.clm_apply hproject

theorem beta_tmul (α : K) (a : A) (b : B) :
    G.beta α (G.tmul a b) = P.tmul (G.e (α * π a)) b := by
  rw [G.beta_apply, G.project_tmul, P.map_tmul, G.mul_eq]

theorem beta_generator (α : K) (b : B) : G.beta α (G.tmul 1 b) = P.tmul (G.e α) b := by
  rw [G.beta_tmul, map_one, mul_one]

theorem beta_dense :
    Dense (Submodule.span ℂ (Set.range fun p : K × M ↦ G.beta p.1 p.2) : Set P.X) := by
  refine Dense.mono (Submodule.span_mono (R := ℂ) ?_) P.dense
  rintro _ ⟨⟨v, b⟩, rfl⟩
  obtain ⟨α, rfl⟩ := G.e.surjective v
  exact ⟨(α, G.tmul 1 b), G.beta_generator α b⟩

/-- Balancing holds on the whole smooth module by density of the pure tensors. -/
theorem beta_balance (α : K) (a : A) (x : M) : G.beta (α * π a) x = G.beta α (G.act a x) := by
  have h : G.beta (α * π a) = (G.beta α).comp (G.act a) := by
    apply ContinuousLinearMap.ext_on G.dense
    rintro _ ⟨⟨c, b⟩, rfl⟩
    change G.beta (α * π a) (G.tmul c b) = G.beta α (G.act a (G.tmul c b))
    rw [G.regular, G.beta_tmul, G.beta_tmul, map_mul π, mul_assoc]
  exact DFunLike.congr_fun h x

variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A jointly continuous complex-bilinear map satisfying the balancing relation over `A`. -/
structure Balanced (f : K →ₗ[ℂ] M →ₗ[ℂ] Y) : Prop where
  joint : Continuous fun p : K × M ↦ f p.1 p.2
  balance : ∀ α a x, f (α * π a) x = f α (G.act a x)

theorem beta_balanced : G.Balanced G.beta.toLinearMap₁₂ :=
  ⟨G.beta_continuous, G.beta_balance⟩

/-- A Banach realization characterized by unique factorization into Banach targets. -/
structure IsCompletion (t : K →ₗ[ℂ] M →ₗ[ℂ] Y) [CompleteSpace Y] : Prop where
  balanced : G.Balanced t
  universal : ∀ {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (f : K →ₗ[ℂ] M →ₗ[ℂ] Z), G.Balanced f →
    ∃! T : Y →L[ℂ] Z, ∀ α x, T (t α x) = f α x

section Factorization

variable (f : K →ₗ[ℂ] M →ₗ[ℂ] Y) (hf : G.Balanced f)

/-- Fix the first argument, retaining continuity for the smooth topology. -/
def sectionMap (α : K) : M →L[ℂ] Y :=
  ⟨f α, hf.joint.comp (.prodMk_right α)⟩

/-- A bounded bilinear map on the two normed factors, obtained by inserting the unit. -/
def generators : V →L[ℂ] B →L[ℂ] Y :=
  let g : V →ₗ[ℂ] B →L[ℂ] Y :=
    { toFun := fun v ↦ (G.sectionMap f hf (G.e.symm v)).comp (G.tmul 1)
      map_add' := by
        intro v v'
        apply ContinuousLinearMap.ext
        intro b
        change f (G.e.symm (v + v')) (G.tmul 1 b) =
          f (G.e.symm v) (G.tmul 1 b) + f (G.e.symm v') (G.tmul 1 b)
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c v
        apply ContinuousLinearMap.ext
        intro b
        change f (G.e.symm (c • v)) (G.tmul 1 b) = c • f (G.e.symm v) (G.tmul 1 b)
        rw [map_smul, map_smul, LinearMap.smul_apply] }
  ⟨g, ContinuousLinearMap.continuous_of_continuous_uncurry g
    (hf.joint.comp ((G.e.symm.continuous.comp continuous_fst).prodMk
      ((G.tmul 1).continuous.comp continuous_snd)))⟩

variable [CompleteSpace Y]

/-- The induced bounded operator on the completed free tensor. -/
def factor : P.X →L[ℂ] Y := P.lift (G.generators f hf)

theorem norm_factor_le : ‖G.factor f hf‖ ≤ ‖G.generators f hf‖ :=
  P.norm_lift_le (G.generators f hf)

theorem factor_tmul (α : K) (b : B) : G.factor f hf (P.tmul (G.e α) b) = f α (G.tmul 1 b) := by
  rw [factor, P.lift_tmul]
  change f (G.e.symm (G.e α)) (G.tmul 1 b) = _
  rw [G.e.symm_apply_apply]

theorem factor_apply (α : K) (x : M) : G.factor f hf (G.beta α x) = f α x := by
  have h : (G.factor f hf).comp (G.beta α) = G.sectionMap f hf α := by
    apply ContinuousLinearMap.ext_on G.dense
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change G.factor f hf (G.beta α (G.tmul a b)) = f α (G.tmul a b)
    rw [G.beta_tmul, G.factor_tmul, hf.balance, G.regular, mul_one]
  exact DFunLike.congr_fun h x

theorem factor_unique (T : P.X →L[ℂ] Y) (h : ∀ α x, T (G.beta α x) = f α x) :
    T = G.factor f hf := by
  apply P.hom_ext
  intro v b
  obtain ⟨α, rfl⟩ := G.e.surjective v
  rw [G.factor_tmul, ← G.beta_generator, h]

include hf in
/-- Every jointly continuous balanced bilinear map factors uniquely through `beta`. -/
theorem universal : ∃! T : P.X →L[ℂ] Y, ∀ α x, T (G.beta α x) = f α x :=
  ⟨G.factor f hf, G.factor_apply f hf, G.factor_unique f hf⟩

end Factorization

theorem isCompletion : G.IsCompletion G.beta.toLinearMap₁₂ := by
  refine ⟨G.beta_balanced, ?_⟩
  intro Z _ _ _ f hf
  exact G.universal f hf

section Equivalence

variable [CompleteSpace Y] (t : K →ₗ[ℂ] M →ₗ[ℂ] Y) (ht : G.IsCompletion t)

/-- Map from any Banach realization of the completed balanced tensor to the free tensor. -/
def toFree : Y →L[ℂ] P.X :=
  (ht.universal G.beta.toLinearMap₁₂ G.beta_balanced).exists.choose

theorem toFree_apply (α : K) (x : M) : G.toFree t ht (t α x) = G.beta α x :=
  (ht.universal G.beta.toLinearMap₁₂ G.beta_balanced).exists.choose_spec α x

/-- Free base change as a continuous linear equivalence. -/
def equiv : Y ≃L[ℂ] P.X :=
  ContinuousLinearEquiv.ofContinuousLinearMap (G.toFree t ht) (G.factor t ht.balanced)
    (by
      apply P.hom_ext
      intro v b
      obtain ⟨α, rfl⟩ := G.e.surjective v
      rw [ContinuousLinearMap.comp_apply, G.factor_tmul, G.toFree_apply, G.beta_generator,
        ContinuousLinearMap.id_apply])
    (by
      apply (ht.universal t ht.balanced).unique
      · intro α x
        rw [ContinuousLinearMap.comp_apply, G.toFree_apply, G.factor_apply]
      · intro α x
        rfl)

theorem equiv_tmul (α : K) (a : A) (b : B) :
    G.equiv t ht (t α (G.tmul a b)) = P.tmul (G.e (α * π a)) b :=
  (G.toFree_apply t ht α (G.tmul a b)).trans (G.beta_tmul α a b)

theorem equiv_symm_tmul (α : K) (b : B) :
    (G.equiv t ht).symm (P.tmul (G.e α) b) = t α (G.tmul 1 b) :=
  G.factor_tmul t ht.balanced α b

end Equivalence

end BaseChange
end HomDescent
