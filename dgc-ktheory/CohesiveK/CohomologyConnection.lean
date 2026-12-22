module

public import CohesiveK.StalkEquivalence

/-!
# The induced flat connection and the signed Euler formula

Project a top cycle onto its class, killing lower degrees. On that truncation
the projection commutes with the connection. Applying it to the square-zero
equation proves the relations on the quotient without assuming flatness on
the original coefficient spaces.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  (E : Bounded A) (n : ℤ)

/-- To compare two linear maps on a given tensor, compare the summands in
its expansion along the form basis. -/
theorem on_components {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f g : V ⊗[k] A.P →ₗ[k] W) (z : V ⊗[k] A.P)
    (h : ∀ a, f (A.component a z ⊗ₜ[k] A.b a) = g (A.component a z ⊗ₜ[k] A.b a)) :
    f z = g z := by
  classical
  let b := equivFinsuppOfBasisRight (M := V) A.b
  have eq := b.symm_apply_apply z
  unfold b at eq
  rw [equivFinsuppOfBasisRight_symm_apply] at eq
  rw [← eq, Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [equivFinsuppOfBasisRight_apply]
  exact h a

/-- Homogeneous inputs in the coefficient truncation FₙE. -/
def InCut (x : E.V) : Prop :=
  x ∈ E.M.cycles n ∨ ∃ i : ℤ, i < n ∧ x ∈ E.M.piece i

theorem cut_one {x : E.V} (hx : x ∈ E.M.cycles n) (i : ι) :
    A.component (.inl i) (E.θ x) ∈ E.M.cycles n := by
  refine ⟨E.one_mem i n x hx.1, mem_ker.mpr ?_⟩
  have e := congrArg (A.component (.inl i)) (E.flat x)
  rw [map_add, mem_ker.mp hx.2, map_zero, map_zero, zero_add, E.one_onForms] at e
  exact e

theorem cut_higher {x : E.V} (hx : E.InCut n x) (j : J) :
    ∃ i : ℤ, i < n ∧ A.component (.inr j) (E.θ x) ∈ E.M.piece i := by
  have ht : 0 < (A.drop (.inr j) : ℤ) := by simp [Positive.drop, dropBy]
  rcases hx with hx | ⟨i, hi, hx⟩
  · exact ⟨_, by omega, E.degree _ n x hx.1⟩
  · exact ⟨_, by omega, E.degree _ i x hx⟩

/-- Extend the projection on top cycles linearly. Its values outside the
truncation will play no role. -/
structure Projection (q : E.V →ₗ[k] (E.cohomology n).V) : Prop where
  cycle : ∀ x : E.M.cycles n, q x.val = (E.boundaries n).mkQ x
  lower : ∀ i : ℤ, i < n → ∀ x ∈ E.M.piece i, q x = 0
  boundary : ∀ x, q (E.M.δ x) = 0

theorem projection_exists : ∃ q, E.Projection n q := by
  obtain ⟨r, hr⟩ := (E.M.cycles n).subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (E.M.cycles n).subtype_injective)
  let q := (E.boundaries n).mkQ.comp (r.comp (E.M.proj n))
  have hc (x : E.M.cycles n) : q x.val = (E.boundaries n).mkQ x := by
    have eq : r x.val = x := DFunLike.congr_fun hr x
    unfold q
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      (E.M.projection n).map_id _ x.property.1, eq]
  refine ⟨q, hc, ?_, ?_⟩
  · intro i hi x hx
    simp only [q, LinearMap.comp_apply, E.M.proj_on n i x hx, ite_eq_right hi.ne, map_zero]
  · intro x
    let y := E.M.proj (n - 1) x
    have h : E.M.δ y = E.M.proj n (E.M.δ x) := by
      unfold y
      rw [E.M.δ_proj, sub_add_cancel]
    have hy : E.M.δ y ∈ E.M.cycles n :=
      ⟨h.symm ▸ (E.M.projection n).map_mem _, E.M.δ_sq y⟩
    have hq : q (E.M.δ x) = q (E.M.δ y) := by
      simp only [q, LinearMap.comp_apply]
      rw [(E.M.projection n).map_id _ hy.1, h]
    rw [hq, hc ⟨_, hy⟩]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩

variable {E n} {q : E.V →ₗ[k] (E.cohomology n).V}

theorem Projection.sign (h : E.Projection n q) {x : E.V} (hx : E.InCut n x) :
    q (E.M.sign x) = (-1 : k) ^ n • q x := by
  rcases hx with hx | ⟨i, hi, hx⟩
  · rw [E.M.sign_on n x hx.1, map_smul]
  · rw [E.M.sign_on i x hx, map_smul, h.lower i hi x hx, smul_zero, smul_zero]

theorem Projection.X (h : E.Projection n q) {x : E.V} (hx : E.InCut n x) (i : ι) :
    q (E.X i x) = (E.cohomology n).X i (q x) := by
  rcases hx with hx | ⟨j, hj, hx⟩
  · rw [h.cycle ⟨x, hx⟩, h.cycle ⟨_, E.cycles_stable n i x hx⟩]
    rfl
  · rw [h.lower j hj _ (E.X_mem i j x hx), h.lower j hj _ hx, map_zero]

/-- The actual coefficient space Hⁿ placed in degree n. -/
abbrev cohomologyComplex (E : Bounded A) (n : ℤ) :=
  stalkComplex (k := k) n (E.cohomology n).V

variable [Fintype ι]

/-- The one-form operator on Hⁿ, with the sign for its original location. -/
abbrev cohomologyForms (E : Bounded A) (n : ℤ) :=
  linearPart A (E.cohomologyComplex n).val (E.cohomology n).X

theorem Projection.positive (h : E.Projection n q) {x : E.V} (hx : E.InCut n x) :
    q.rTensor A.P (E.θ x) = E.cohomologyForms n (q x) := by
  apply A.ext
  rintro (i | j)
  · rw [A.component_map]
    change _ = A.component (.inl i) (linearPart A (E.cohomologyComplex n).val
      (E.cohomology n).X (q x))
    rw [linearPart_coeff (A := A) (E.cohomologyComplex n).val (E.cohomology n).X (q x) i]
    have hx' : E.InCut n (E.X i x) := by
      rcases hx with hx | ⟨j, hj, hx⟩
      · exact Or.inl (E.cycles_stable n i x hx)
      · exact Or.inr ⟨j, hj, E.X_mem i j _ hx⟩
    change _ = (-1 : k) ^ n • (E.cohomology n).X i (q x)
    rw [← h.X hx, ← h.sign hx', X_apply, E.M.sign_sq]
  · obtain ⟨i, hi, hy⟩ := E.cut_higher n hx j
    unfold cohomologyForms
    rw [A.component_map, h.lower i hi _ hy,
      linearPart_higher (A := A) (E.cohomologyComplex n).val (E.cohomology n).X (q x) j]

theorem Projection.onForms (h : E.Projection n q) (x : E.M.cycles n) :
    q.rTensor A.P (A.onForms E.M E.θ (E.θ x.val)) =
      A.onForms (E.cohomologyComplex n).val (E.cohomologyForms n)
        (q.rTensor A.P (E.θ x.val)) := by
  let G := E.cohomologyComplex n
  let H := E.cohomologyForms n
  apply on_components (A := A) ((q.rTensor A.P).comp (A.onForms E.M E.θ))
    ((A.onForms G.val H).comp (q.rTensor A.P)) (E.θ x.val)
  intro a
  have hx : E.InCut n (A.component a (E.θ x.val)) := by
    cases a with
    | inl i => exact Or.inl (E.cut_one n x.property i)
    | inr j => exact Or.inr (E.cut_higher n (Or.inl x.property) j)
  have s : q (E.M.sign (A.component a (E.θ x.val))) =
      G.val.sign (q (A.component a (E.θ x.val))) := h.sign hx
  simp only [LinearMap.comp_apply, rTensor_tmul, A.onForms_tmul, map_add, h.boundary,
    ← A.right_map, s, h.positive hx]
  rfl

variable (E n)

/-- The projected connection on Hⁿ is flat. Only its action on cycles is used. -/
theorem cohomology_integrable :
    A.Integrable (E.cohomologyComplex n).val (E.cohomologyForms n) := by
  intro y
  obtain ⟨q, h⟩ := E.projection_exists n
  obtain ⟨x, rfl⟩ := (E.boundaries n).mkQ_surjective y
  have he := congrArg (q.rTensor A.P) (E.flat x.val)
  rw [mem_ker.mp x.property.2, map_zero, zero_add, map_zero, h.onForms x,
    h.positive (Or.inl x.property), h.cycle x] at he
  change E.cohomologyForms n 0 + _ = _
  rwa [map_zero, zero_add]

/-- The flat object on Hⁿ. Its operators are induced by (-1)ⁿ times the
one-form component, without any assumption on curvature in the original degree. -/
abbrev flatCohomology : A.Heart where
  V := (E.cohomology n).V
  X := (E.cohomology n).X
  rel := (linearPart_flat_iff A (E.cohomologyComplex n).val (E.cohomology n).X
    (fun i _ ↦ (map_zero ((E.cohomology n).X i)).symm)
    (fun i x ↦ (map_smul ((E.cohomology n).X i) ((-1 : k) ^ n) x).symm)).mp
      (E.cohomology_integrable n)

theorem flatCohomology_action (i : ι) (x : E.M.cycles n) :
    (E.flatCohomology n).X i ((E.boundaries n).mkQ x) =
      (-1 : k) ^ n • (E.boundaries n).mkQ
        ⟨A.component (.inl i) (E.θ x.val), E.cut_one n x.property i⟩ := by
  rw [← map_smul]
  apply congrArg (E.boundaries n).mkQ
  exact Subtype.ext (E.M.sign_on n _ (E.cut_one n x.property i).1)

theorem flatCohomology_finite : HasFiniteSupport fun i ↦
    signed i (Rep.cls (E.flatCohomology i)) := by
  apply E.M.support.finite_toSet.subset
  intro i hi
  by_contra h
  apply hi
  have hz : Rep.cls (E.flatCohomology i) = 0 := Rep.cls_zero (E.cohomology_zero i h)
  change signed i (Rep.cls (E.flatCohomology i)) = 0
  rw [hz, signed_zero]

/-- The coefficient formula of Corollary 4.4 in the strict presentation. -/
theorem euler_formula :
    (stalkEquiv A).symm (cls E) = ∑ᶠ i, signed i (Rep.cls (E.flatCohomology i)) := by
  apply (stalkEquiv A).injective
  rw [AddEquiv.apply_symm_apply]
  apply detect_injective A
  rw [detect_cls, E.euler_cohomology]
  change _ = ((detect A).comp (inclusion A)) _
  rw [detect_inclusion, map_finsum _ E.flatCohomology_finite]
  apply finsum_congr
  intro i
  rw [signed_map, Rep.relax_cls]

end CohesiveK.Bounded
