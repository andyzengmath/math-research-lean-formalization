module

public import HomDescent.BaseChange
public import Mathlib.Topology.DenseEmbedding

/-!
# A Banach realization of balanced scalar extension

The elementary tensor `α ⊗ x` is the vector `act' α (vector x)`.
The universal property uses jointly continuous balanced bilinear maps.
Banach coordinates let us use it with completed modules carrying their
own topological vector space instances.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe w

/-- Normed coordinates on a completed module. -/
structure BanachModel (L : Type w) [AddCommGroup L] [Module ℂ L] [TopologicalSpace L] where
  Y : Type w
  [group : NormedAddCommGroup Y]
  [space : NormedSpace ℂ Y]
  [complete : CompleteSpace Y]
  equiv : L ≃L[ℂ] Y

attribute [instance] BanachModel.group BanachModel.space BanachModel.complete

variable {A K : Type*} [Ring A] [Algebra ℂ A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  {L : Type w} [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L]

/-- The specified completed module realizes the balanced tensor for Banach targets.
The coefficient algebra and the smooth module may live in other universes. -/
structure BalancedExtension (π : A →ₐ[ℂ] K) (act : A →ₐ[ℂ] (M →L[ℂ] M))
    (act' : K →ₐ[ℂ] (L →L[ℂ] L)) where
  model : BanachModel L
  vector : M →L[ℂ] L
  joint : Continuous fun p : K × M ↦ act' p.1 (vector p.2)
  equivariant : ∀ a x, vector (act a x) = act' (π a) (vector x)
  span : Dense (Submodule.span ℂ (Set.range fun p : K × M ↦ act' p.1 (vector p.2)) : Set L)
  universal : ∀ {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (f : K →ₗ[ℂ] M →ₗ[ℂ] Z), Continuous (fun p : K × M ↦ f p.1 p.2) →
    (∀ α a x, f (α * π a) x = f α (act a x)) →
    ∃! T : L →L[ℂ] Z, ∀ α x, T (act' α (vector x)) = f α x

omit [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L] in
theorem BanachModel.hausdorff (e : BanachModel L) : T2Space L :=
  T2Space.of_injective_continuous e.equiv.injective e.equiv.continuous

namespace BalancedExtension

variable {π : A →ₐ[ℂ] K} {act : A →ₐ[ℂ] (M →L[ℂ] M)} {act' : K →ₐ[ℂ] (L →L[ℂ] L)}
  (E : BalancedExtension π act act')

/-- A dense coefficient projection suffices for density on module vectors.
The approximation is performed with the smooth vector held fixed. -/
theorem dense (hπ : DenseRange π) : DenseRange E.vector := by
  let V := LinearMap.range E.vector.toLinearMap
  have h : Submodule.span ℂ (Set.range fun p : K × M ↦ act' p.1 (E.vector p.2)) ≤
      V.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨α, x⟩, rfl⟩
    change act' α (E.vector x) ∈ V.topologicalClosure
    refine hπ.induction_on α ?_ ?_
    · exact V.isClosed_topologicalClosure.preimage (E.joint.comp (.prodMk_left x))
    · intro a
      exact V.le_topologicalClosure ⟨act a x, E.equivariant a x⟩
  intro y
  exact (Submodule.topologicalClosure_minimal _ h V.isClosed_topologicalClosure) (E.span y)

variable {N : Type w} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  (e : BanachModel N)

include e in
theorem hom_ext [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N] {f g : L →L[ℂ] N}
    (h : ∀ α x, f (act' α (E.vector x)) = g (act' α (E.vector x))) : f = g := by
  let _ : T2Space N := e.hausdorff
  apply ContinuousLinearMap.ext_on E.span
  rintro _ ⟨⟨α, x⟩, rfl⟩
  exact h α x

variable (f : K →ₗ[ℂ] M →ₗ[ℂ] N) (joint : Continuous (fun p : K × M ↦ f p.1 p.2))
  (balance : ∀ α a x, f (α * π a) x = f α (act a x))

include e joint balance in
theorem lift_exists :
    ∃ T : L →L[ℂ] N, ∀ α x, T (act' α (E.vector x)) = f α x := by
  let g := f.compr₂ e.equiv.toLinearEquiv.toLinearMap
  have h (α a x) : g (α * π a) x = g α (act a x) :=
    congrArg e.equiv (balance α a x)
  obtain ⟨T, ht⟩ := (E.universal g (e.equiv.continuous.comp joint) h).exists
  refine ⟨e.equiv.symm.toContinuousLinearMap.comp T, fun α x ↦ ?_⟩
  change e.equiv.symm (T (act' α (E.vector x))) = _
  rw [ht]
  exact e.equiv.symm_apply_apply _

/-- Factorization into another completed module in Banach coordinates. -/
def lift : L →L[ℂ] N := (E.lift_exists e f joint balance).choose

theorem lift_tmul (α : K) (x : M) :
    E.lift e f joint balance (act' α (E.vector x)) = f α x :=
  (E.lift_exists e f joint balance).choose_spec α x

end BalancedExtension

end HomDescent
