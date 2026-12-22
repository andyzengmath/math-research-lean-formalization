module

public import CohesiveK.Cubic
public import CohesiveK.Presentation
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-!
# The exact heart of the cubic example

All short exact sequences with horizontal arrows are used. Exactness on the one-eigenspace
is proved by lifting a vector and applying the idempotent. Rank-nullity then proves
additivity of both multiplicities.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic

open Function LinearMap Module

universe u

variable {k : Type u} [Field k]

/-- A flat connection on a finite-dimensional coefficient space, in the coordinates of
`classify` and `flat_iff`. -/
structure Flat (k : Type u) [Field k] where
  V : Type u
  [group : AddCommGroup V]
  [space : Module k V]
  [finite : FiniteDimensional k V]
  X : Module.End k V
  flat : IsIdempotentElem X

attribute [instance] Flat.group Flat.space Flat.finite

/-- An elementary dimension lemma used for underlying and restricted sequences. -/
theorem dim_exact {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W] [FiniteDimensional k V]
    {i : U →ₗ[k] V} {p : V →ₗ[k] W} (hi : Injective i) (h : Exact i p)
    (hp : Surjective p) : finrank k V = finrank k U + finrank k W := by
  have eq := p.finrank_range_add_finrank_ker
  rw [h.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi, LinearMap.range_eq_top.mpr hp,
    finrank_top, add_comm] at eq
  exact eq.symm

namespace Flat

variable {A B C : Flat k}

/-- A coefficient map is horizontal when it intertwines the operators. -/
def Horizontal (A B : Flat k) (f : A.V →ₗ[k] B.V) : Prop := ∀ v, B.X (f v) = f (A.X v)

/-- Short exactness of the underlying vector spaces, with both maps horizontal. -/
def ShortExact (A B C : Flat k) : Prop :=
  ∃ (i : A.V →ₗ[k] B.V) (p : B.V →ₗ[k] C.V),
    Horizontal A B i ∧ Horizontal B C p ∧ Injective i ∧ Exact i p ∧ Surjective p

/-- Restriction of a horizontal map to the images of the idempotents. -/
def onImage (f : A.V →ₗ[k] B.V) (h : Horizontal A B f) : A.X.range →ₗ[k] B.X.range :=
  f.restrict fun v hv ↦ B.flat.mem_range_iff.mpr ((h v).trans
    (congrArg f (A.flat.mem_range_iff.mp hv)))

theorem ShortExact.dim (h : ShortExact A B C) :
    finrank k B.V = finrank k A.V + finrank k C.V := by
  obtain ⟨i, p, _, _, hi, he, hp⟩ := h
  exact dim_exact hi he hp

theorem ShortExact.image_dim (h : ShortExact A B C) :
    finrank k B.X.range = finrank k A.X.range + finrank k C.X.range := by
  obtain ⟨i, p, fi, fp, hi, he, hp⟩ := h
  refine dim_exact (i := onImage i fi) (p := onImage p fp) ?_ ?_ ?_
  · exact fun _ _ eq ↦ Subtype.ext (hi (congrArg Subtype.val eq))
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (he y.val).mp (congrArg Subtype.val hy)
      refine ⟨A.X.rangeRestrict x, Subtype.ext ?_⟩
      change i (A.X x) = y.val
      rw [← fi, hx, B.flat.mem_range_iff.mp y.property]
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (he.apply_apply_eq_zero x.val)
  · intro z
    obtain ⟨y, hy⟩ := hp z.val
    refine ⟨B.X.rangeRestrict y, Subtype.ext ?_⟩
    change p (B.X y) = z.val
    rw [← fp, hy, C.flat.mem_range_iff.mp z.property]

theorem ShortExact.kernel_dim (h : ShortExact A B C) :
    finrank k B.X.ker = finrank k A.X.ker + finrank k C.X.ker := by
  have := h.dim
  have := h.image_dim
  have := A.X.finrank_range_add_finrank_ker
  have := B.X.finrank_range_add_finrank_ker
  have := C.X.finrank_range_add_finrank_ker
  omega

variable (k)

/-- The exact Grothendieck group uses just the short exact sequence relations. -/
def relations : Relations (Flat k) where
  sequence := ShortExact
  null _ := False

abbrev K₀ := (relations k).K₀

variable {k}

/-- The class of a flat connection. -/
abbrev cls (A : Flat k) : K₀ k := (relations k).cls A

/-- The two eigenspace dimensions, extended additively to virtual classes. -/
def multiplicities (k : Type u) [Field k] : K₀ k →+ ℤ × ℤ :=
  (relations k).descend (fun A ↦ ((finrank k A.X.ker : ℤ), (finrank k A.X.range : ℤ)))
    (fun _ _ _ h ↦ by
      change ShortExact _ _ _ at h
      simp [h.image_dim, h.kernel_dim])
    (fun _ h ↦ False.elim h)

@[simp] theorem multiplicities_cls (A : Flat k) :
    multiplicities k (cls A) = ((finrank k A.X.ker : ℤ), (finrank k A.X.range : ℤ)) :=
  (relations k).descend_cls _ _ _ A

/-- A space with the zero or identity operator, according to the chosen eigenvalue. -/
abbrev scalar (k : Type u) [Field k] (b : Bool) (V : Type u)
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] : Flat k where
  V := V
  X := if b then 1 else 0
  flat := by cases b <;> simp [isIdempotentElem_iff]

/-- The two lines in Example 5.3, in order of eigenvalue. -/
abbrev line (k : Type u) [Field k] (b : Bool) : Flat k := scalar k b k

theorem scalar_horizontal {U W : Type u} [AddCommGroup U] [AddCommGroup W]
    [Module k U] [Module k W] [FiniteDimensional k U] [FiniteDimensional k W]
    (b : Bool) (f : U →ₗ[k] W) : Horizontal (scalar k b U) (scalar k b W) f := by
  intro v
  cases b <;> simp [scalar]

/-- Split off one scalar line by transporting the usual product sequence. -/
theorem scalar_step {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (b : Bool) (e : (k × W) ≃ₗ[k] V) :
    ShortExact (line k b) (scalar k b V) (scalar k b W) := by
  let i := e.toLinearMap.comp (inl k k W)
  let p := (snd k k W).comp e.symm.toLinearMap
  refine ⟨i, p, scalar_horizontal _ _, scalar_horizontal _ _, ?_, ?_, ?_⟩
  · intro a a' h
    exact congrArg Prod.fst (e.injective h)
  · intro v
    constructor
    · intro hv
      refine ⟨(e.symm v).1, ?_⟩
      change (e.symm v).2 = 0 at hv
      change e ((e.symm v).1, 0) = v
      rw [← hv, Prod.mk.eta, e.apply_symm_apply]
    · rintro ⟨a, rfl⟩
      simp [i, p]
  · intro w
    exact ⟨e (0, w), by simp [p]⟩

/-- A scalar class is determined by its dimension, including dimension zero. -/
theorem scalar_cls (b : Bool) (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] :
    cls (scalar k b V) = (finrank k V : ℤ) • cls (line k b) := by
  suffices ∀ n : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W],
      finrank k W = n → cls (scalar k b W) = (n : ℤ) • cls (line k b) from
    this _ V rfl
  intro n
  induction n with
  | zero =>
    intro W _ _ _ h
    have : Subsingleton W := finrank_zero_iff.mp h
    have seq : ShortExact (scalar k b W) (scalar k b W) (scalar k b W) := by
      refine ⟨LinearMap.id, 0, scalar_horizontal _ _, scalar_horizontal _ _, ?_, ?_, ?_⟩
      · exact injective_id
      · exact fun w ↦ ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ rfl⟩
      · exact fun w ↦ ⟨0, Subsingleton.elim _ _⟩
    have e : cls (scalar k b W) = cls (scalar k b W) + cls (scalar k b W) :=
      (relations k).additivity seq
    simpa using (add_left_cancel ((add_zero _).trans e)).symm
  | succ n ih =>
    intro W _ _ _ h
    let e : (k × (Fin n → k)) ≃ₗ[k] W :=
      LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod, h, add_comm])
    have step : cls (scalar k b W) = cls (line k b) + cls (scalar k b (Fin n → k)) :=
      (relations k).additivity (scalar_step b e)
    rw [step, ih (Fin n → k) (by simp)]
    simp [add_smul, add_comm]

/-- The canonical short exact sequence ker X → V → im X is horizontal. -/
theorem kernel_image (A : Flat k) :
    ShortExact (scalar k false A.X.ker) A (scalar k true A.X.range) := by
  refine ⟨A.X.ker.subtype, A.X.rangeRestrict, ?_, ?_, A.X.ker.subtype_injective, ?_, ?_⟩
  · intro v
    change A.X v.val = A.X.ker.subtype 0
    exact (mem_ker.mp v.property).trans (map_zero _).symm
  · intro v
    apply Subtype.ext
    exact (DFunLike.congr_fun A.flat.eq v).symm
  · rw [LinearMap.exact_iff, ker_rangeRestrict, Submodule.range_subtype]
  · exact LinearMap.range_eq_top.mp (range_rangeRestrict _)

theorem expansion (A : Flat k) :
    cls A = (finrank k A.X.ker : ℤ) • cls (line k false) +
      (finrank k A.X.range : ℤ) • cls (line k true) := by
  have h : cls A = cls (scalar k false A.X.ker) + cls (scalar k true A.X.range) :=
    (relations k).additivity (kernel_image A)
  rw [h, scalar_cls false A.X.ker, scalar_cls true A.X.range]

@[simp] theorem line_zero (k : Type u) [Field k] :
    multiplicities k (cls (line k false)) = (1, 0) := by
  rw [multiplicities_cls]
  have e : (line k false).X = (0 : k →ₗ[k] k) := rfl
  rw [e, ker_zero, range_zero, finrank_top, finrank_bot, finrank_self]
  rfl

@[simp] theorem line_one (k : Type u) [Field k] :
    multiplicities k (cls (line k true)) = (0, 1) := by
  rw [multiplicities_cls]
  have e : (line k true).X = (LinearMap.id : k →ₗ[k] k) := rfl
  rw [e, ker_id, range_id, finrank_top, finrank_bot, finrank_self]
  rfl

/-- Send the standard basis to the two line classes. -/
def assemble (k : Type u) [Field k] : ℤ × ℤ →+ K₀ k :=
  (zmultiplesHom _ (cls (line k false))).coprod (zmultiplesHom _ (cls (line k true)))

theorem assemble_comp (k : Type u) [Field k] :
    (assemble k).comp (multiplicities k) = AddMonoidHom.id (K₀ k) := by
  apply (relations k).hom_ext
  intro A
  rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  exact (expansion A).symm

theorem multiplicities_comp (k : Type u) [Field k] :
    (multiplicities k).comp (assemble k) = AddMonoidHom.id (ℤ × ℤ) := by
  apply AddMonoidHom.ext
  rintro ⟨m, n⟩
  simp only [AddMonoidHom.comp_apply, assemble, AddMonoidHom.coprod_apply, zmultiplesHom_apply,
    map_add, map_zsmul, line_zero, line_one]
  simp

/-- The integral calculation of K₀ of the exact heart in Example 5.3. -/
def kZeroEquiv (k : Type u) [Field k] : K₀ k ≃+ ℤ × ℤ :=
  (multiplicities k).toAddEquiv (assemble k) (assemble_comp k) (multiplicities_comp k)

end Flat

end CohesiveK.Cubic
