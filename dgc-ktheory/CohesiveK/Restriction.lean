module

public import CohesiveK.Bounded

/-!
# Strict subobjects and quotients for arbitrary positive forms

Use any graded subcomplex stable under all form coefficients. The positive
component restricts through the injection and descends through the quotient.
The same two maps reflect the flatness equation.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  {E F : Bounded A} {C : Cubic.Twist.Complexes k}

/-- Intertwining the coefficient differential and every positive component
reflects the flatness equation through an injection. -/
theorem integrable_of_injective {i : C.val.V →ₗ[k] E.V}
    (hi : Cubic.Twist.Strict C.val E.M i) (inj : Injective i)
    {θ : C.val.V →ₗ[k] C.val.V ⊗[k] A.P}
    (h : ∀ x, E.θ (i x) = i.rTensor A.P (θ x)) : A.Integrable C.val θ := by
  intro x
  apply A.map_injective inj
  rw [map_add, map_zero, ← onForms_map hi h, ← h, ← h, ← hi.δ]
  exact E.flat _

/-- Stability of the image of a subcomplex under every form component. -/
def Stable (E : Bounded A) (C : Cubic.Twist.Complexes k) (i : C.val.V →ₗ[k] E.V) : Prop :=
  ∀ a x, A.component a (E.θ (i x)) ∈ i.range

/-- Restrict the connection to the given coefficient complex. Only a vector-space
retraction is used. -/
theorem restrict_exists {i : C.val.V →ₗ[k] E.V}
    (hi : Cubic.Twist.Strict C.val E.M i) (inj : Injective i) (st : Stable E C i) :
    ∃ θ : C.val.V →ₗ[k] C.val.V ⊗[k] A.P,
      (∀ x, E.θ (i x) = i.rTensor A.P (θ x)) ∧ A.Integrable C.val θ ∧
      ∀ a n x, x ∈ C.val.piece n → A.component a (θ x) ∈ C.val.piece (n - A.drop a) := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr inj)
  have ri (x) : r (i x) = x := DFunLike.congr_fun hr x
  let θ := (r.rTensor A.P).comp (E.θ.comp i)
  have h (x) : E.θ (i x) = i.rTensor A.P (θ x) := by
    apply A.ext
    intro a
    obtain ⟨y, hy⟩ := st a x
    change _ = A.component a (i.rTensor A.P (r.rTensor A.P (E.θ (i x))))
    rw [A.component_map, A.component_map, ← hy, ri]
  refine ⟨θ, h, integrable_of_injective (C := C) (E := E) hi inj h, ?_⟩
  intro a n x hx
  let j := n - A.drop a
  have mem := E.degree a n _ (hi.graded n x hx)
  rw [h, A.component_map] at mem
  have he : C.val.proj j (A.component a (θ x)) = A.component a (θ x) := by
    apply inj
    rw [← hi.proj]
    exact (E.M.projection j).map_id _ mem
  exact he ▸ (C.val.projection j).map_mem _

variable {f : E.V →ₗ[k] F.V}

/-- The ordinary quotient of the two coefficient complexes. -/
abbrev quotientComplex (h : Strict E F f) : Cubic.Twist.Complexes k :=
  ⟨Cubic.Twist.cokernel f h.chain, by
    constructor
    · apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := f.range.mkQ_surjective y
      change f.range.mkQ (F.M.X x) = 0
      rw [F.C.property.1, LinearMap.zero_apply, map_zero]
    · apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := f.range.mkQ_surjective y
      change f.range.mkQ (F.M.Y x) = 0
      rw [F.C.property.2, LinearMap.zero_apply, map_zero]⟩

theorem quotient_chain (h : Strict E F f) :
    Cubic.Twist.Strict F.M (quotientComplex h).val f.range.mkQ :=
  ⟨fun _ v hv ↦ ⟨v, hv, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Descend every positive-form term through the same quotient. -/
def quotientForms (h : Strict E F f) :
    (F.V ⧸ f.range) →ₗ[k] (F.V ⧸ f.range) ⊗[k] A.P :=
  f.range.liftQ ((f.range.mkQ.rTensor A.P).comp F.θ) <| by
    rintro _ ⟨x, rfl⟩
    rw [mem_ker, LinearMap.comp_apply, h.positive, ← LinearMap.rTensor_comp_apply]
    have zero : f.range.mkQ.comp f = 0 := by
      ext v
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
    rw [zero, LinearMap.rTensor_zero, LinearMap.zero_apply]

theorem quotientForms_mk (h : Strict E F f) (x : F.V) :
    quotientForms h (f.range.mkQ x) = f.range.mkQ.rTensor A.P (F.θ x) := rfl

/-- Quotient by any strict image. -/
abbrev quotient (h : Strict E F f) : Bounded A where
  C := quotientComplex h
  θ := quotientForms h
  degree := by
    rintro a n _ ⟨x, hx, rfl⟩
    rw [quotientForms_mk, A.component_map]
    exact ⟨_, F.degree a n x hx, rfl⟩
  flat y := by
    obtain ⟨x, rfl⟩ := f.range.mkQ_surjective y
    rw [(quotient_chain h).δ, quotientForms_mk, quotientForms_mk,
      onForms_map (quotient_chain h) (quotientForms_mk h), ← map_add, F.flat, map_zero]

theorem quotient_exact (h : Strict E F f) (inj : Injective f) :
    ShortExact E F (quotient h) :=
  ⟨f, f.range.mkQ, h, ⟨quotient_chain h, quotientForms_mk h⟩, inj,
    LinearMap.exact_iff.mpr f.range.ker_mkQ, f.range.mkQ_surjective⟩

end CohesiveK.Bounded
