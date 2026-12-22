module

public import CohesiveK.FormMaps
public import CohesiveK.StalkEquivalence

/-!
# Homotopy equivalence and the induced one-form operators

A closed map intertwines the one-form components only up to a boundary.
On coefficient cohomology the induced maps are horizontal. This proves
invariance of the integral Euler class under changes of representatives.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F : Bounded A}

/-- Homotopy to the identity, with a right-linear homotopy on all forms. -/
def HomotopicId (E : Bounded A) (f : Module.End k E.Space) : Prop :=
  ∃ H : Module.End k E.Space, Degree E E (-1) H ∧ RightLinear E E H ∧
    ∀ v, f v = v + (E.total (H v) + H (E.total v))

/-- Isomorphism of representatives in H⁰. -/
def HomotopyEquiv (E F : Bounded A) : Prop :=
  ∃ (f : E.Space →ₗ[k] F.Space) (g : F.Space →ₗ[k] E.Space),
    Closed E F f ∧ Closed F E g ∧ HomotopicId E (g.comp f) ∧ HomotopicId F (f.comp g)

theorem HomotopyEquiv.refl (E : Bounded A) : HomotopyEquiv E E := by
  have hi : Closed E E LinearMap.id :=
    ⟨fun n x hx ↦ by rw [add_zero]; exact hx, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have h : HomotopicId E LinearMap.id := by
    refine ⟨0, fun _ _ _ ↦ zero_mem _, ?_, ?_⟩
    · intro v p
      exact (E.act_zero p).symm
    · intro v
      simp
  exact ⟨LinearMap.id, LinearMap.id, hi, hi, h, h⟩

variable {f : E.Space →ₗ[k] F.Space} {g : F.Space →ₗ[k] E.Space}

/-- One-form term of a map on coefficient vectors. -/
def first (E F : Bounded A) (f : E.Space →ₗ[k] F.Space) (i : ι) : E.V →ₗ[k] F.V :=
  (A.component (.inl i)).comp ((snd k F.V _).comp (f.comp (inl k E.V _)))

theorem RightLinear.first_order (h : RightLinear E F f) (i : ι) (v : E.Space) :
    A.component (.inl i) (f v).2 =
      first E F f i v.1 + Bounded.constant E F f (A.component (.inl i) v.2) := by
  have hz (z : E.V ⊗[k] A.P) :
      A.component (.inl i) (f (0, z)).2 = Bounded.constant E F f (A.component (.inl i) z) := by
    induction z with
    | tmul x a =>
      rw [show (0, x ⊗ₜ[k] a) = E.act (x, 0) a by simp [act], h]
      simp only [act, map_add, Positive.component_tmul, A.right_no_one, map_smul, add_zero]
      rfl
    | add z w hz hw =>
      rw [show ((0 : E.V), z + w) = (0, z) + (0, w) by simp, map_add, Prod.snd_add, map_add,
        hz, hw, ← map_add, ← map_add]
  obtain ⟨x, z⟩ := v
  conv_lhs => rw [show (x, z) = (x, 0) + (0, z) by simp, map_add, Prod.snd_add, map_add, hz]
  rfl

theorem Closed.first_order (h : Closed E F f) (i : ι) (x : E.V) :
    A.component (.inl i) (F.θ (constant E F f x)) + F.M.δ (first E F f i x) =
      first E F f i (E.M.δ x) + constant E F f (A.component (.inl i) (E.θ x)) := by
  have he := (congrArg (fun v ↦ A.component (.inl i) v.2)
    (h.comm (x, 0))).trans (h.linear.first_order i _)
  rw [E.total_apply, map_zero, add_zero] at he
  change A.component (.inl i) (F.θ (constant E F f x) +
    A.onForms F.M F.θ (f (x, 0)).2) = _ at he
  rw [map_add, F.one_onForms] at he
  exact he

/-- The constant component sends cycles to cycles. -/
def Closed.onCycles (h : Closed E F f) (n : ℤ) :
    E.M.cycles n →ₗ[k] F.M.cycles n :=
  (constant E F f).restrict fun x hx ↦ ⟨h.coefficient.graded n x hx.1,
    mem_ker.mpr (by rw [h.coefficient.δ, mem_ker.mp hx.2, map_zero])⟩

/-- The induced map of coefficient cohomology. -/
def Closed.onCohomology (h : Closed E F f) (n : ℤ) :
    (E.cohomology n).V →ₗ[k] (F.cohomology n).V :=
  (E.boundaries n).mapQ (F.boundaries n) (h.onCycles n) fun x hx ↦ by
    obtain ⟨y, hy⟩ := hx
    refine ⟨constant E F f y, ?_⟩
    change F.M.δ (constant E F f y) = constant E F f x.val
    rw [h.coefficient.δ, show E.M.δ y = x.val from hy]

theorem Closed.onCohomology_mk (h : Closed E F f) (n : ℤ) (x : E.M.cycles n) :
    h.onCohomology n ((E.boundaries n).mkQ x) = (F.boundaries n).mkQ (h.onCycles n x) := rfl

/-- The discrepancy on a cycle is the boundary of the signed one-form term. -/
theorem Closed.discrepancy (h : Closed E F f) (i : ι) (x : E.V) (hx : E.M.δ x = 0) :
    F.X i (constant E F f x) - constant E F f (E.X i x) =
      F.M.δ (F.M.sign (first E F f i x)) := by
  have he := h.first_order i x
  rw [hx, map_zero, zero_add] at he
  rw [X_apply, X_apply, ← h.coefficient.sign, ← map_sub, ← he,
    sub_add_cancel_left, map_neg, F.M.sign_δ, neg_neg]

theorem Closed.horizontal (h : Closed E F f) (n : ℤ) :
    Rep.Hom (E.cohomology n) (F.cohomology n) (h.onCohomology n) := by
  intro i y
  obtain ⟨x, rfl⟩ := (E.boundaries n).mkQ_surjective y
  change (F.boundaries n).mkQ (F.cycleX n i (h.onCycles n x)) =
    (F.boundaries n).mkQ (h.onCycles n (E.cycleX n i x))
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨_, (h.discrepancy i x.val (mem_ker.mp x.property.2)).symm⟩

theorem HomotopicId.on_coefficients (h : HomotopicId E (g.comp f)) (hg : RightLinear F E g) :
    ∃ s : Module.End k E.V, ∀ x,
      constant F E g (constant E F f x) = x + (E.M.δ (s x) + s (E.M.δ x)) := by
  obtain ⟨H, _, lin, hh⟩ := h
  refine ⟨constant E E H, fun x ↦ ?_⟩
  have eq := congrArg Prod.fst (hh (x, 0))
  rw [LinearMap.comp_apply, hg.constant, Prod.fst_add, Prod.fst_add, lin.constant] at eq
  exact eq

theorem HomotopicId.leftInverse (h : HomotopicId E (g.comp f))
    (hf : Closed E F f) (hg : Closed F E g) (n : ℤ) :
    LeftInverse (hg.onCohomology n) (hf.onCohomology n) := by
  obtain ⟨s, hs⟩ := h.on_coefficients hg.linear
  intro y
  obtain ⟨x, rfl⟩ := (E.boundaries n).mkQ_surjective y
  rw [hf.onCohomology_mk, hg.onCohomology_mk, ← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨s x.val, ?_⟩
  change E.M.δ (s x.val) = constant F E g (constant E F f x.val) - x.val
  rw [hs, mem_ker.mp x.property.2, map_zero, add_zero, add_sub_cancel_left]

theorem HomotopyEquiv.cohomology_iso (h : HomotopyEquiv E F) (n : ℤ) :
    Rep.Iso (E.cohomology n) (F.cohomology n) := by
  obtain ⟨_, _, hf, hg, hl, hr⟩ := h
  exact (hf.horizontal n).iso_of_bijective
    ⟨(hl.leftInverse hf hg n).injective, (hr.leftInverse hg hf n).surjective⟩

theorem HomotopyEquiv.cls_eq [Fintype ι] (h : HomotopyEquiv E F) : cls E = cls F := by
  apply detect_injective A
  rw [detect_cls, detect_cls, E.euler_cohomology, F.euler_cohomology]
  exact finsum_congr fun i ↦ congrArg (signed i) (h.cohomology_iso i).cls_eq

end CohesiveK.Bounded
