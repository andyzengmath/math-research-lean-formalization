module

public import Mathlib.Algebra.FreeAlgebra
public import CohesiveK.Heart

/-!
# Finite-dimensional systems of operators

A set of noncommutative relations cuts out a category of finite-dimensional
representations. The relations need only be imposed on the given generators.
Subobjects and quotients inherit them, even for infinitely many generators.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Function LinearMap Module

universe u v

variable {k : Type u} [Field k] {ι : Type v}

/-- Evaluating a word commutes with any intertwiner of the letters. -/
theorem intertwine_eval {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {X : ι → Module.End k V} {Y : ι → Module.End k W}
    {f : V →ₗ[k] W} (hf : ∀ a v, Y a (f v) = f (X a v)) (r : FreeAlgebra k ι) :
    ∀ v, FreeAlgebra.lift k Y r (f v) = f (FreeAlgebra.lift k X r v) := by
  induction r using FreeAlgebra.induction with
  | grade0 t => intro v; simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => intro v; simp [hf]
  | mul r s hr hs => intro v; simp only [map_mul, mul_apply_eq_comp, hs, hr]
  | add r s hr hs => intro v; simp [hr, hs]

/-- An action in generator coordinates. The carrier and the field are in the same universe. -/
structure Rep (P : Set (FreeAlgebra k ι)) where
  V : Type u
  [group : AddCommGroup V]
  [space : Module k V]
  [finite : FiniteDimensional k V]
  X : ι → Module.End k V
  rel : ∀ r ∈ P, FreeAlgebra.lift k X r = 0

attribute [instance] Rep.group Rep.space Rep.finite

namespace Rep

variable {P : Set (FreeAlgebra k ι)} {A B C : Rep P}

/-- The horizontal maps in generator coordinates. -/
def Hom (A B : Rep P) (f : A.V →ₗ[k] B.V) : Prop :=
  ∀ a x, B.X a (f x) = f (A.X a x)

theorem hom_id (A : Rep P) : Hom A A LinearMap.id := fun _ _ ↦ rfl

theorem hom_zero (A B : Rep P) : Hom A B 0 := fun _ _ ↦ map_zero _

theorem Hom.comp {f : A.V →ₗ[k] B.V} {g : B.V →ₗ[k] C.V}
    (hg : Hom B C g) (hf : Hom A B f) : Hom A C (g.comp f) :=
  fun a x ↦ (hg a (f x)).trans (congrArg g (hf a x))

theorem Hom.inverse {f : A.V ≃ₗ[k] B.V} (hf : Hom A B f.toLinearMap) :
    Hom B A f.symm.toLinearMap := by
  intro a y
  apply f.injective
  change f (A.X a (f.symm y)) = f (f.symm (B.X a y))
  rw [f.apply_symm_apply, ← show B.X a (f (f.symm y)) = f (A.X a (f.symm y)) from
    hf a (f.symm y), f.apply_symm_apply]

/-- Horizontal isomorphism, permitting different vector space carriers. -/
def Iso (A B : Rep P) : Prop := ∃ e : A.V ≃ₗ[k] B.V, Hom A B e.toLinearMap

theorem Hom.iso_of_bijective {f : A.V →ₗ[k] B.V} (hf : Hom A B f) (h : Bijective f) :
    Iso A B := ⟨LinearEquiv.ofBijective f h, hf⟩

@[refl] theorem Iso.refl (A : Rep P) : Iso A A := ⟨LinearEquiv.refl _ _, A.hom_id⟩

@[symm] theorem Iso.symm (h : Iso A B) : Iso B A := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, he.inverse⟩

@[trans] theorem Iso.trans (h : Iso A B) (g : Iso B C) : Iso A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  exact ⟨e.trans f, hf.comp he⟩

/-- Stability is simultaneous for all letters. -/
def Stable (A : Rep P) (U : Submodule k A.V) : Prop := ∀ a x, x ∈ U → A.X a x ∈ U

theorem Hom.ker {f : A.V →ₗ[k] B.V} (h : Hom A B f) : A.Stable f.ker := by
  intro a x hx
  rw [mem_ker, ← h, mem_ker.mp hx, map_zero]

theorem Hom.range {f : A.V →ₗ[k] B.V} (h : Hom A B f) : B.Stable f.range := by
  rintro a _ ⟨x, rfl⟩
  exact ⟨_, (h a x).symm⟩

/-- The subrepresentation on an invariant subspace. -/
abbrev sub (A : Rep P) (U : Submodule k A.V) (h : A.Stable U) : Rep P where
  V := U
  X a := (A.X a).restrict (h a)
  rel r hr := by
    apply LinearMap.ext
    intro x
    apply U.subtype_injective
    have e := intertwine_eval (X := fun a ↦ (A.X a).restrict (h a)) (Y := A.X)
      (f := U.subtype) (fun _ _ ↦ rfl) r x
    rw [A.rel r hr] at e
    exact e.symm.trans (map_zero U.subtype).symm

/-- The quotient representation. -/
abbrev factor (A : Rep P) (U : Submodule k A.V) (h : A.Stable U) : Rep P where
  V := A.V ⧸ U
  X a := U.mapQ U (A.X a) fun _ hx ↦ h a _ hx
  rel r hr := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := U.mkQ_surjective y
    have e := intertwine_eval (X := A.X)
      (Y := fun a ↦ U.mapQ U (A.X a) fun _ hx ↦ h a _ hx) (f := U.mkQ)
      (fun _ _ ↦ rfl) r x
    rw [A.rel r hr] at e
    exact e.trans (map_zero U.mkQ)

theorem sub_hom {U : Submodule k A.V} (h : A.Stable U) :
    Hom (A.sub U h) A U.subtype := fun _ _ ↦ rfl

theorem factor_hom {U : Submodule k A.V} (h : A.Stable U) :
    Hom A (A.factor U h) U.mkQ := fun _ _ ↦ rfl

/-- Use all horizontal short exact sequences. No invariant complement is required. -/
def ShortExact (A B C : Rep P) : Prop :=
  ∃ (i : A.V →ₗ[k] B.V) (p : B.V →ₗ[k] C.V),
    Hom A B i ∧ Hom B C p ∧ Injective i ∧ Exact i p ∧ Surjective p

theorem ShortExact.dim (h : ShortExact A B C) :
    finrank k B.V = finrank k A.V + finrank k C.V := by
  obtain ⟨_, _, _, _, hi, he, hp⟩ := h
  exact Cubic.dim_exact hi he hp

theorem Hom.quotient_exact {f : A.V →ₗ[k] B.V} (h : Hom A B f) (hf : Injective f) :
    ShortExact A B (B.factor f.range h.range) :=
  ⟨f, f.range.mkQ, h, factor_hom h.range, hf, LinearMap.exact_iff.mpr f.range.ker_mkQ,
    f.range.mkQ_surjective⟩

/-- Simplicity in terms of invariant subspaces. -/
def Simple (A : Rep P) : Prop :=
  Nontrivial A.V ∧ ∀ U : Submodule k A.V, A.Stable U → U = ⊥ ∨ U = ⊤

theorem Simple.injective_or_zero (h : A.Simple) {f : A.V →ₗ[k] B.V} (hf : Hom A B f) :
    Injective f ∨ f = 0 :=
  (h.2 _ hf.ker).imp ker_eq_bot.mp ker_eq_top.mp

/-- Horizontal maps between simple objects are either zero or isomorphisms. -/
theorem Simple.bijective_or_zero (ha : A.Simple) (hb : B.Simple)
    {f : A.V →ₗ[k] B.V} (hf : Hom A B f) : Bijective f ∨ f = 0 := by
  rcases ha.injective_or_zero hf with hi | hz
  · rcases hb.2 _ hf.range with hr | hr
    · exact Or.inr (range_eq_bot.mp hr)
    · exact Or.inl ⟨hi, range_eq_top.mp hr⟩
  · exact Or.inr hz

/-- A nonzero finite-dimensional representation contains a simple one. -/
theorem has_simple (A : Rep P) (ha : Nontrivial A.V) :
    ∃ S : Rep P, S.Simple ∧ ∃ i : S.V →ₗ[k] A.V, Hom S A i ∧ Injective i := by
  classical
  let q (n : ℕ) := ∃ (B : Rep P) (i : B.V →ₗ[k] A.V),
    Hom B A i ∧ Injective i ∧ Nontrivial B.V ∧ finrank k B.V = n
  have hex : ∃ n, q n := ⟨_, A, LinearMap.id, A.hom_id, injective_id, ha, rfl⟩
  obtain ⟨B, i, hi, inj, hn, hdim⟩ := Nat.find_spec hex
  refine ⟨B, ⟨hn, ?_⟩, i, hi, inj⟩
  intro U hU
  by_cases hz : U = ⊥
  · exact Or.inl hz
  right
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [hdim]
  exact Nat.find_min' hex ⟨B.sub U hU, i.comp U.subtype, hi.comp (sub_hom hU),
    inj.comp U.subtype_injective, Submodule.nontrivial_iff_ne_bot.mpr hz, rfl⟩

end Rep

end CohesiveK
