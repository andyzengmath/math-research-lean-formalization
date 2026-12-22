module

public import CohesiveK.HomotopyClasses

import Mathlib.Tactic.Abel

/-!
# The morphism complexes

Homogeneous right-linear maps with the commutator differential of §2.
Reduction to the coefficients respects both composition and the differential.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G : Bounded A} {i j : ℤ}

/-- Homogeneous elements span the total module, even for infinitely many forms. -/
theorem total_spans (E : Bounded A) (U : Submodule k E.Space)
    (h : ∀ n, E.piece n ≤ U) : U = ⊤ := by
  have pure : (U.comap (inl k E.V _)) = ⊤ :=
    E.M.spans _ fun n _ hx ↦ h n (E.pure_mem hx)
  have base (a : ι ⊕ J) (x : E.V) : (0, x ⊗ₜ[k] A.b a) ∈ U := by
    let f := (inr k E.V _).comp ((TensorProduct.mk k E.V A.P).flip (A.b a))
    have hf : U.comap f = ⊤ := by
      apply E.M.spans
      intro n v hv
      have e := h _ (E.act_basis (E.pure_mem hv) a)
      change (0, v ⊗ₜ[k] A.b a) ∈ U
      simpa only [act, map_zero, add_zero] using e
    exact Submodule.eq_top_iff'.mp hf x
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨x, z⟩
  have hz : (0, z) ∈ U :=
    tensor_mem (A := A) (U.comap (inr k E.V _)) z fun a ↦ base a _
  rw [show (x, z) = (x, 0) + (0, z) by simp]
  exact add_mem (show (x, 0) ∈ U from Submodule.eq_top_iff'.mp pure x) hz

theorem parity_on (E : Bounded A) {n : ℤ} {v : E.Space} (hv : v ∈ E.piece n) :
    E.parity v = (-1 : k) ^ n • v := by
  refine Prod.ext (E.M.sign_on n _ hv.1) ?_
  apply A.ext
  intro a
  change A.component a (E.sign v.2) = A.component a ((-1 : k) ^ n • v.2)
  rw [component_sign, E.M.sign_on _ _ (hv.2 a), smul_smul, map_smul,
    ← zpow_natCast, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    show ((A.drop a + 1 : ℕ) : ℤ) + (n - 1 - A.drop a) = n by omega]

theorem Degree.parity {f : E.Space →ₗ[k] F.Space} (h : Degree E F j f) (x : E.Space) :
    F.parity (f x) = (-1 : k) ^ j • f (E.parity x) := by
  have he : (F.parity.comp f).eqLocus ((-1 : k) ^ j • f.comp E.parity) = ⊤ := by
    apply E.total_spans
    intro n v hv
    rw [mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      E.parity_on hv, F.parity_on (h n v hv), map_smul, smul_smul,
      ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_comm]
  exact mem_eqLocus.mp (Submodule.eq_top_iff'.mp he x)

theorem act_smul (E : Bounded A) (c : k) (x : E.Space) (p : A.P) :
    E.act (c • x) p = c • E.act x p := by simp [act, smul_tmul', smul_add]

/-- The j-th Hom space. There is no sign in right-linearity. -/
def homSpace (E F : Bounded A) (j : ℤ) : Submodule k (E.Space →ₗ[k] F.Space) where
  carrier := {f | Degree E F j f ∧ RightLinear E F f}
  zero_mem' := ⟨fun _ _ _ ↦ zero_mem _, fun _ p ↦ (F.act_zero p).symm⟩
  add_mem' := by
    rintro f g ⟨df, lf⟩ ⟨dg, lg⟩
    exact ⟨fun n x hx ↦ add_mem (df n x hx) (dg n x hx),
      fun x p ↦ by rw [LinearMap.add_apply, lf, lg, LinearMap.add_apply, act_add]⟩
  smul_mem' := by
    rintro c f ⟨df, lf⟩
    exact ⟨fun n x hx ↦ Submodule.smul_mem _ c (df n x hx),
      fun x p ↦ by
        rw [LinearMap.smul_apply, lf, LinearMap.smul_apply, act_smul]⟩

theorem homSpace_comp {f : E.Space →ₗ[k] F.Space} {g : F.Space →ₗ[k] G.Space}
    (hg : g ∈ homSpace F G j) (hf : f ∈ homSpace E F i) :
    g.comp f ∈ homSpace E G (j + i) := by
  refine ⟨?_, fun x p ↦ by rw [LinearMap.comp_apply, hf.2, hg.2, LinearMap.comp_apply]⟩
  intro n x hx
  rw [add_comm j, ← add_assoc]
  exact hg.1 _ _ (hf.1 n x hx)

/-- The commutator in degree j, initially on the ambient space of linear maps. -/
def commutator (E F : Bounded A) (j : ℤ) : Module.End k (E.Space →ₗ[k] F.Space) where
  toFun f := F.total.comp f - (-1 : k) ^ j • f.comp E.total
  map_add' f g := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, smul_add]
    abel
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    simp [smul_sub, smul_comm c]

theorem commutator_apply (E F : Bounded A) (j : ℤ) (f : E.Space →ₗ[k] F.Space) (x : E.Space) :
    commutator E F j f x = F.total (f x) - (-1 : k) ^ j • f (E.total x) := rfl

theorem commutator_mem {f : E.Space →ₗ[k] F.Space} (hf : f ∈ homSpace E F j) :
    commutator E F j f ∈ homSpace E F (j + 1) := by
  constructor
  · intro n x hx
    rw [commutator_apply, ← add_assoc]
    refine sub_mem (F.total_degree _ _ (hf.1 _ _ hx)) (Submodule.smul_mem _ _ ?_)
    rw [add_right_comm]
    exact hf.1 _ _ (E.total_degree _ _ hx)
  · intro x p
    rw [commutator_apply, hf.2, signed_rule, signed_rule, map_add, hf.2, hf.2,
      hf.1.parity, act_smul, commutator_apply, act_sub, act_smul, smul_add]
    abel

theorem commutator_sq (E F : Bounded A) (j : ℤ) (f : E.Space →ₗ[k] F.Space) :
    commutator E F (j + 1) (commutator E F j f) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [commutator_apply, map_sub, map_smul, E.square_zero, F.square_zero, map_zero,
    Cubic.Twist.sign_succ, neg_smul, smul_zero, sub_zero, zero_sub, sub_self, LinearMap.zero_apply]

theorem commutator_comp (i j : ℤ) (g : F.Space →ₗ[k] G.Space) (f : E.Space →ₗ[k] F.Space) :
    commutator E G (j + i) (g.comp f) =
      (commutator F G j g).comp f + (-1 : k) ^ j • g.comp (commutator E F i f) := by
  apply LinearMap.ext
  intro x
  simp only [commutator_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_smul, smul_sub, smul_smul, zpow_add₀ (show (-1 : k) ≠ 0 by simp)]
  abel

theorem constant_comp {g : F.Space →ₗ[k] G.Space} (hg : RightLinear F G g)
    (f : E.Space →ₗ[k] F.Space) :
    constant E G (g.comp f) = (constant F G g).comp (constant E F f) :=
  LinearMap.ext fun x ↦ hg.constant (f (x, 0))

theorem constant_commutator {f : E.Space →ₗ[k] F.Space} (hf : RightLinear E F f) (j : ℤ) :
    constant E F (commutator E F j f) =
      F.M.δ.comp (constant E F f) - (-1 : k) ^ j • (constant E F f).comp E.M.δ := by
  apply LinearMap.ext
  intro x
  change (commutator E F j f (x, 0)).1 = _
  rw [commutator_apply, Prod.fst_sub, Prod.smul_fst, hf.constant]
  rfl

/-- Cocycles of the morphism complex. -/
def homCycles (E F : Bounded A) (j : ℤ) : Submodule k (E.Space →ₗ[k] F.Space) :=
  homSpace E F j ⊓ (commutator E F j).ker

/-- The image of d in the cocycles. -/
def homBoundaries (E F : Bounded A) (j : ℤ) : Submodule k (homCycles E F j) :=
  ((homSpace E F (j - 1)).map (commutator E F (j - 1))).comap (homCycles E F j).subtype

theorem image_in_cycles :
    (homSpace E F j).map (commutator E F j) ≤ homCycles E F (j + 1) := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨commutator_mem hf, commutator_sq E F j f⟩

/-- Cohomology in degree j of the actual right-linear Hom complex. -/
abbrev homCohomology (E F : Bounded A) (j : ℤ) :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := k) (M := homCycles E F j))
    (homBoundaries E F j)

theorem mem_homCycles_zero {f : E.Space →ₗ[k] F.Space} :
    f ∈ homCycles E F 0 ↔ Closed E F f := by
  constructor
  · rintro ⟨⟨d, l⟩, h⟩
    refine ⟨d, l, fun x ↦ ?_⟩
    have he := DFunLike.congr_fun (mem_ker.mp h) x
    simpa [commutator_apply, sub_eq_zero] using he
  · intro h
    refine ⟨⟨h.degree, h.linear⟩, mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro x
    simp [commutator_apply, h.comm]

theorem homotopicId_iff {f : Module.End k E.Space} :
    HomotopicId E f ↔ f - LinearMap.id ∈
      (homSpace E E (-1)).map (commutator E E (-1)) := by
  constructor
  · rintro ⟨s, d, l, e⟩
    refine ⟨s, ⟨d, l⟩, LinearMap.ext fun x ↦ ?_⟩
    simp [commutator_apply, e]
  · rintro ⟨s, ⟨d, l⟩, e⟩
    refine ⟨s, d, l, fun x ↦ ?_⟩
    have he := DFunLike.congr_fun e x
    simp only [commutator_apply, zpow_neg, zpow_one, inv_neg, inv_one, neg_smul,
      one_smul, sub_neg_eq_add, LinearMap.sub_apply, id_apply] at he
    rw [he, add_sub_cancel]

theorem Closed.id (E : Bounded A) : Closed E E LinearMap.id :=
  ⟨fun n _ hx ↦ by rw [add_zero]; exact hx, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem Closed.comp {g : F.Space →ₗ[k] G.Space} {f : E.Space →ₗ[k] F.Space}
    (hg : Closed F G g) (hf : Closed E F f) : Closed E G (g.comp f) := by
  refine ⟨?_, fun x p ↦ by rw [LinearMap.comp_apply, hf.linear, hg.linear]; rfl, ?_⟩
  · intro n x hx
    simpa only [add_zero, LinearMap.comp_apply] using hg.degree _ _ (hf.degree n x hx)
  · intro x
    rw [LinearMap.comp_apply, hg.comm, hf.comm, LinearMap.comp_apply]

/-- The class of a degree-zero closed morphism in H⁰. -/
def Closed.classOf {f : E.Space →ₗ[k] F.Space} (h : Closed E F f) :
    homCohomology E F 0 :=
  Submodule.mkQ (M := homCycles E F 0) (R := k) (homBoundaries E F 0)
    ⟨f, mem_homCycles_zero.mpr h⟩

theorem Closed.class_eq_iff {f g : E.Space →ₗ[k] F.Space}
    (hf : Closed E F f) (hg : Closed E F g) :
    hf.classOf = hg.classOf ↔ f - g ∈
      (homSpace E F (-1)).map (commutator E F (-1)) := by
  have eq := Submodule.Quotient.eq (M := homCycles E F 0) (R := k) (homBoundaries E F 0)
    (x := ⟨f, mem_homCycles_zero.mpr hf⟩) (y := ⟨g, mem_homCycles_zero.mpr hg⟩)
  rw [show (-1 : ℤ) = 0 - 1 by omega]
  exact eq

/-- The equivalence relation on vertices of triangles tests invertibility in H⁰. -/
theorem homotopyEquiv_iff_hZero :
    HomotopyEquiv E F ↔ ∃ (f : E.Space →ₗ[k] F.Space) (g : F.Space →ₗ[k] E.Space)
      (hf : Closed E F f) (hg : Closed F E g),
      (hg.comp hf).classOf = (Closed.id E).classOf ∧
      (hf.comp hg).classOf = (Closed.id F).classOf := by
  constructor
  · rintro ⟨f, g, hf, hg, hl, hr⟩
    exact ⟨f, g, hf, hg, ((hg.comp hf).class_eq_iff _).mpr (homotopicId_iff.mp hl),
      ((hf.comp hg).class_eq_iff _).mpr (homotopicId_iff.mp hr)⟩
  · rintro ⟨f, g, hf, hg, hl, hr⟩
    exact ⟨f, g, hf, hg, homotopicId_iff.mpr (((hg.comp hf).class_eq_iff _).mp hl),
      homotopicId_iff.mpr (((hf.comp hg).class_eq_iff _).mp hr)⟩

end CohesiveK.Bounded
