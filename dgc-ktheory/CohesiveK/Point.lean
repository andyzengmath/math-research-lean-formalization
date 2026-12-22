module

public import CohesiveK.Flatness
public import CohesiveK.SimpleBasis

/-!
# The exact group of flat connections over a point

We present the source group using tensor-valued connections, independently of
the basis of one-forms. Change of coordinates preserves the underlying vector
spaces and linear maps. This identifies all short exact sequences on the two sides.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Point

open Module Function TensorProduct

universe u v

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {W Z : Type*}
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
  (b : Basis ι k W) (d : W →ₗ[k] Z) (μ : W →ₗ[k] W →ₗ[k] Z)

/-- A finite-dimensional flat connection on an ungraded coefficient space. -/
structure Connection (d : W →ₗ[k] Z) (μ : W →ₗ[k] W →ₗ[k] Z) where
  V : Type u
  [group : AddCommGroup V]
  [space : Module k V]
  [finite : FiniteDimensional k V]
  D : V →ₗ[k] V ⊗[k] W
  flat : Flat d μ D

attribute [instance] Connection.group Connection.space Connection.finite

/-- The trivial line. -/
abbrev trivialLine : Connection d μ where
  V := k
  D := 0
  flat := LinearMap.comp_zero _

/-- The exact structure in §4, including all horizontal extensions. -/
def ShortExact (A B C : Connection d μ) : Prop :=
  ∃ (i : A.V →ₗ[k] B.V) (p : B.V →ₗ[k] C.V),
    Horizontal A.D B.D i ∧ Horizontal B.D C.D p ∧ Injective i ∧ Exact i p ∧ Surjective p

/-- The exact group in the connection description. -/
def relations : Relations (Connection d μ) where
  sequence := ShortExact d μ
  null _ := False

abbrev K₀ := (relations d μ).K₀

variable {d μ}

abbrev cls (A : Connection d μ) := (relations d μ).cls A

/-- Write the connection in generator coordinates. -/
abbrev toRep (A : Connection d μ) : Rep (equations b d μ) where
  V := A.V
  X := coeff b A.D
  rel := (curvature_eq_zero_iff b d μ _).mp
    ((flat_iff b d μ _).mp (by rw [form_coeff]; exact A.flat))

/-- Form a connection from any action satisfying the relations. -/
abbrev toConnection (A : Rep (equations b d μ)) : Connection d μ where
  V := A.V
  D := form b A.X
  flat := (flat_iff b d μ _).mpr ((curvature_eq_zero_iff b d μ _).mpr A.rel)

@[simp] theorem toConnection_toRep (A : Connection d μ) :
    toConnection b (toRep b A) = A := by
  cases A
  unfold toConnection toRep
  simp

@[simp] theorem toRep_toConnection (A : Rep (equations b d μ)) :
    toRep b (toConnection b A) = A := by
  cases A
  unfold toRep toConnection
  simp

theorem hom_iff (A B : Connection d μ) (f : A.V →ₗ[k] B.V) :
    Horizontal A.D B.D f ↔ Rep.Hom (toRep b A) (toRep b B) f := by
  have h := horizontal_iff b (coeff b A.D) (coeff b B.D) f
  rw [form_coeff, form_coeff] at h
  exact h

theorem exact_iff (A B C : Connection d μ) :
    ShortExact d μ A B C ↔ Rep.ShortExact (toRep b A) (toRep b B) (toRep b C) := by
  unfold ShortExact Rep.ShortExact
  simp only [hom_iff b]

theorem exact_iff_rep (A B C : Rep (equations b d μ)) :
    ShortExact d μ (toConnection b A) (toConnection b B) (toConnection b C) ↔
      Rep.ShortExact A B C := by
  rw [exact_iff b, toRep_toConnection, toRep_toConnection, toRep_toConnection]

variable (d μ)

/-- The change of coordinates on objects. On arrows the functors act by the
identity on the underlying linear map, as proved in `hom_iff`. -/
def objectEquiv : Connection d μ ≃ Rep (equations b d μ) where
  toFun := toRep b
  invFun := toConnection b
  left_inv := toConnection_toRep b
  right_inv := toRep_toConnection b

/-- Exact functor to representations on Grothendieck groups. -/
def toRepMap : K₀ d μ →+ Rep.K₀ (equations b d μ) :=
  (relations d μ).descend (fun A ↦ Rep.cls (toRep b A))
    (fun _ _ _ h ↦ Rep.ShortExact.add ((exact_iff b _ _ _).mp h)) (fun _ h ↦ False.elim h)

/-- Inverse exact functor on Grothendieck groups. -/
def toConnectionMap : Rep.K₀ (equations b d μ) →+ K₀ d μ :=
  (Rep.relations _).descend (fun A ↦ cls (toConnection b A))
    (fun _ _ _ h ↦ (relations d μ).additivity ((exact_iff_rep b _ _ _).mpr h))
    (fun _ h ↦ False.elim h)

@[simp] theorem toRepMap_cls (A : Connection d μ) :
    toRepMap b d μ (cls A) = Rep.cls (toRep b A) := (relations d μ).descend_cls _ _ _ _

@[simp] theorem toConnectionMap_cls (A : Rep (equations b d μ)) :
    toConnectionMap b d μ (Rep.cls A) = cls (toConnection b A) :=
  (Rep.relations _).descend_cls _ _ _ _

/-- The isomorphism induced on exact K₀ by the representation equivalence. -/
def repEquiv : K₀ d μ ≃+ Rep.K₀ (equations b d μ) :=
  (toRepMap b d μ).toAddEquiv (toConnectionMap b d μ)
    (by
      apply (relations d μ).hom_ext
      intro A
      rw [AddMonoidHom.comp_apply, toRepMap_cls, toConnectionMap_cls, toConnection_toRep]
      rfl)
    (by
      apply (Rep.relations _).hom_ext
      intro A
      rw [AddMonoidHom.comp_apply, toConnectionMap_cls, toRepMap_cls, toRep_toConnection]
      rfl)

/-- Coordinates on the exact heart indexed by horizontal isomorphism classes of simples. -/
def kZeroEquiv : K₀ d μ ≃+ (Rep.Irr (equations b d μ) →₀ ℤ) :=
  (repEquiv b d μ).trans (Rep.kZeroEquiv _)

theorem simple_basis (A : Connection d μ) (h : (toRep b A).Simple) :
    kZeroEquiv b d μ (cls A) = Finsupp.single (Rep.label h) 1 := by
  change Rep.kZeroEquiv _ (toRepMap b d μ (cls A)) = _
  rw [toRepMap_cls, Rep.simple_basis h]

/-- The class of the trivial line defines the unit map without coordinates. -/
def unit : ℤ →+ K₀ d μ := zmultiplesHom _ (cls (trivialLine d μ))

/-- Forget the flat connection. -/
def forget : K₀ d μ →+ ℤ :=
  (relations d μ).descend (fun A ↦ (finrank k A.V : ℤ)) (by
    rintro A B C ⟨i, p, _, _, inj, e, surj⟩
    rw [Cubic.dim_exact inj e surj, Nat.cast_add]) (fun _ h ↦ False.elim h)

@[simp] theorem forget_cls (A : Connection d μ) : forget d μ (cls A) = (finrank k A.V : ℤ) :=
  (relations d μ).descend_cls _ _ _ _

theorem trivial_simple : (toRep b (trivialLine d μ)).Simple := by
  refine ⟨inferInstanceAs (Nontrivial k), ?_⟩
  intro U _
  exact eq_bot_or_eq_top (U : Submodule k k)

theorem unit_formula (n : ℤ) :
    kZeroEquiv b d μ (unit d μ n) = unitMap (Rep.label (trivial_simple b d μ)) n := by
  change kZeroEquiv b d μ (n • cls (trivialLine d μ)) = _
  rw [map_zsmul, simple_basis b d μ _ (trivial_simple b d μ)]
  simp [unitMap]

theorem forget_formula (z : K₀ d μ) :
    forget d μ z = dimensionMap Rep.weight (kZeroEquiv b d μ z) := by
  have h : forget d μ = (Rep.forget _).comp (toRepMap b d μ) := by
    apply (relations d μ).hom_ext
    intro A
    rw [AddMonoidHom.comp_apply, toRepMap_cls, Rep.forget_cls, forget_cls]
  rw [h, AddMonoidHom.comp_apply, Rep.forget_formula]
  rfl

/-- A line horizontally isomorphic to the trivial connection. -/
def Trivial (S : Connection d μ) : Prop :=
  ∃ e : S.V ≃ₗ[k] k, Horizontal S.D (trivialLine d μ).D e.toLinearMap

/-- A filtration as in Corollary 5.1, given by successively taking the quotient
by a trivial line. -/
inductive Filtered : Connection d μ → Prop where
  | nil {A : Connection d μ} (hz : finrank k A.V = 0) : Filtered A
  | step {S A B : Connection d μ} (hs : Trivial d μ S) (e : ShortExact d μ S A B)
      (tail : Filtered B) : Filtered A

theorem trivial_iff (A : Connection d μ) :
    Trivial d μ A ↔ Rep.Iso (toRep b A) (toRep b (trivialLine d μ)) := by
  unfold Trivial Rep.Iso
  exact exists_congr fun e ↦ hom_iff b A (trivialLine d μ) e.toLinearMap

/-- The filtration condition is intrinsic to connections. -/
theorem filtration_iff :
    (∀ A : Connection d μ, Filtered d μ A) ↔ Subsingleton (Rep.Irr (equations b d μ)) := by
  rw [← Rep.filtration_iff (trivial_simple b d μ)]
  constructor
  · intro h B
    suffices ∀ A : Connection d μ, Filtered d μ A →
        Rep.FilteredBy (toRep b (trivialLine d μ)) (toRep b A) by
      simpa only [toRep_toConnection] using this (toConnection b B) (h _)
    intro A ha
    induction ha with
    | nil hz => exact .nil hz
    | step hs e _ ih =>
      exact .step ((trivial_iff b d μ _).mp hs) ((exact_iff b _ _ _).mp e) ih
  · intro h A
    have f := h (toRep b A)
    suffices ∀ B : Rep (equations b d μ),
        Rep.FilteredBy (toRep b (trivialLine d μ)) B → Filtered d μ (toConnection b B) by
      simpa only [toConnection_toRep] using this _ f
    intro B hB
    induction hB with
    | nil hz => exact .nil hz
    | step hs e _ ih =>
      refine .step ?_ ((exact_iff_rep b _ _ _).mpr e) ih
      rwa [trivial_iff b, toRep_toConnection]

include b in
/-- The unit and dimension tests on the exact heart, with the third condition of
Corollary 5.1 stated on the original tensor-valued connections. -/
theorem criterion :
    (Bijective (unit d μ) ↔ ∀ A : Connection d μ, Filtered d μ A) ∧
    (Bijective (forget d μ) ↔ ∀ A : Connection d μ, Filtered d μ A) := by
  have h := comparison_criterion (Rep.label (trivial_simple b d μ)) Rep.weight (finrank_self k)
  have hu : kZeroEquiv b d μ ∘ unit d μ = unitMap (Rep.label (trivial_simple b d μ)) :=
    funext (unit_formula b d μ)
  have hq : ⇑(forget d μ) = (dimensionMap Rep.weight : (Rep.Irr (equations b d μ) →₀ ℤ) →+ ℤ)
      ∘ kZeroEquiv b d μ := funext (forget_formula b d μ)
  rw [filtration_iff b, ← (kZeroEquiv b d μ).bijective.of_comp_iff' (unit d μ), hu, hq]
  exact ⟨h.1, (Bijective.of_comp_iff _ (kZeroEquiv b d μ).bijective).trans h.2⟩

end CohesiveK.Point
