module

public import CohesiveK.Subquotients
public import CohesiveK.Comparison

/-!
# Additivity and uniqueness of the simple factors

The index set is the quotient of simple objects by horizontal isomorphism.
A filtration is built from the bottom, so each step exhibits a simple subobject
of the current quotient. Intersecting with a subobject proves additivity and
then uniqueness, with no choice of a simultaneous diagonalization.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open Function LinearMap Module Finsupp

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}
  {A B C S : Rep P}

/-- A simple object together with its proof of simplicity. -/
abbrev Simples (P : Set (FreeAlgebra k ι)) := {A : Rep P // A.Simple}

/-- Simple objects up to horizontal isomorphism. -/
def isoSetoid (P : Set (FreeAlgebra k ι)) : Setoid (Simples P) where
  r A B := Iso A.val B.val
  iseqv := ⟨fun A ↦ Iso.refl A.val, fun h ↦ Iso.symm h, fun h g ↦ Iso.trans h g⟩

abbrev Irr (P : Set (FreeAlgebra k ι)) := Quotient (isoSetoid P)

/-- The index of the simple object. -/
def label (h : S.Simple) : Irr P := Quotient.mk (isoSetoid P) ⟨S, h⟩

theorem label_eq_iff (ha : A.Simple) (hb : B.Simple) :
    label ha = label hb ↔ Iso A B :=
  ⟨Quotient.exact, @Quotient.sound _ (isoSetoid P) ⟨A, ha⟩ ⟨B, hb⟩⟩

/-- Composition series with a specified multiplicity vector. -/
inductive Series : Rep P → (Irr P →₀ ℤ) → Prop where
  | nil {A : Rep P} (h : finrank k A.V = 0) : Series A 0
  | step {S A B : Rep P} {m : Irr P →₀ ℤ} (hs : S.Simple) (e : ShortExact S A B)
      (tail : Series B m) : Series A (single (label hs) 1 + m)

theorem series_exists (A : Rep P) : ∃ m, Series A m := by
  suffices ∀ n, ∀ B : Rep P, finrank k B.V = n → ∃ m, Series B m from this _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hn
    by_cases hz : finrank k B.V = 0
    · exact ⟨_, Series.nil hz⟩
    obtain ⟨S, hs, i, hi, hinj⟩ := B.has_simple (finrank_pos_iff.mp (Nat.pos_of_ne_zero hz))
    have seq := hi.quotient_exact hinj
    have lt : finrank k (B.V ⧸ i.range) < n := by
      rw [← hn, seq.dim]
      exact Nat.lt_add_of_pos_left (finrank_pos_iff.mpr hs.1)
    obtain ⟨_, h⟩ := ih _ lt (B.factor i.range hi.range) rfl
    exact ⟨_, Series.step hs seq h⟩

variable {m n : Irr P →₀ ℤ}

/-- A filtration of B induces filtrations of A and C with the same factors in total. -/
theorem Series.split (h : Series B m) (e : ShortExact A B C) :
    ∃ x y, Series A x ∧ Series C y ∧ m = x + y := by
  induction h generalizing A C with
  | nil hz =>
    have d := e.dim
    exact ⟨0, 0, .nil (by omega), .nil (by omega), (zero_add _).symm⟩
  | step hs ht _ ih =>
    rcases e.remove_simple hs ht with ⟨A', ea, et⟩ | ⟨C', ec, et⟩
    · obtain ⟨x, y, ax, cy, rfl⟩ := ih et
      exact ⟨_, _, .step hs ea ax, cy, (add_assoc _ _ _).symm⟩
    · obtain ⟨x, y, ax, cy, rfl⟩ := ih et
      exact ⟨_, _, ax, .step hs ec cy, add_left_comm _ _ _⟩

theorem Series.of_zero (h : Series A m) (hz : finrank k A.V = 0) : m = 0 := by
  cases h with
  | nil => rfl
  | step hs e _ =>
    have := (finrank_pos_iff (R := k)).mpr hs.1
    have := e.dim
    omega

theorem Simple.iso_of_exact (ha : A.Simple) (hs : Nontrivial S.V) (h : ShortExact S A B) :
    Iso S A := by
  obtain ⟨i, _, hi, _, inj, _, _⟩ := h
  refine hi.iso_of_bijective ⟨inj, range_eq_top.mp ?_⟩
  apply (ha.2 _ hi.range).resolve_left
  intro hz
  obtain ⟨x, hx⟩ := exists_ne (0 : S.V)
  exact hx (inj (by rw [range_eq_bot.mp hz]; rfl))

theorem Series.of_simple (h : Series S m) (hs : S.Simple) :
    m = single (label hs) 1 := by
  cases h with
  | nil hz => exact (Nat.ne_of_gt (finrank_pos_iff.mpr hs.1) hz).elim
  | step ht e tail =>
    have iso := hs.iso_of_exact ht.1 e
    have hd := iso.choose.finrank_eq
    have := e.dim
    rw [tail.of_zero (by omega), add_zero, (label_eq_iff ht hs).mpr iso]

/-- Jordan–Hölder for these systems, retaining multiplicities as integers. -/
theorem Series.unique (h : Series A m) (g : Series A n) : m = n := by
  induction h generalizing n with
  | nil hz => exact (g.of_zero hz).symm
  | step hs e _ ih =>
    obtain ⟨x, y, sx, tail, rfl⟩ := g.split e
    rw [sx.of_simple hs, ih tail]

/-- The unique vector of simple factors. -/
def factors (A : Rep P) : Irr P →₀ ℤ := (series_exists A).choose

theorem factors_spec (A : Rep P) : Series A A.factors := (series_exists A).choose_spec

theorem ShortExact.factors_add (e : ShortExact A B C) :
    B.factors = A.factors + C.factors := by
  obtain ⟨x, y, ax, cy, h⟩ := B.factors_spec.split e
  rw [h, ax.unique A.factors_spec, cy.unique C.factors_spec]

theorem Simple.factors_eq (h : S.Simple) : S.factors = single (label h) 1 :=
  S.factors_spec.of_simple h

end CohesiveK.Rep
