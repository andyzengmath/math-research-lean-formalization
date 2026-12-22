module

public import GlobalResolutions.Retract
public import GlobalResolutions.RestrictedComplex

@[expose] public section

/-!
# The mixed Hom summands

A closed degree-zero idempotent splits the coefficient object formally.
For example, taking two projections in the endomorphisms of a direct sum
realizes the maps from one summand to the other by the condition L x R = x.
Both the differential and pullback respect the two projections.
-/

open CategoryTheory HomologicalComplex

noncomputable section

namespace GlobalResolutions.TwistedPrism

universe u

variable {A B : Type u} [Ring A] [Ring B]
    {C : Cochains A} {E : Cochains B}
    {S : Subring A} {T : Subring B} {W V : Twisting C}

/-- A closed degree-zero idempotent satisfying the restrictions on morphisms. -/
structure Projector (S : Subring A) (V : Twisting C) where
  val : A
  degree : val ∈ C.grade 0
  mem : val ∈ S
  closed : C.D V V 0 val = 0
  idem : val * val = val

namespace Projector

variable (l : Projector S W) (r : Projector S V) (hD : C.Stable S W V)

/-- The projection onto morphisms with prescribed target and source summands. -/
def block :
    C.restrictedHomComplex S W V hD ⟶ C.restrictedHomComplex S W V hD :=
  restrictMap hD hD
    (C.conjugation W V W V l.degree l.closed r.degree r.closed)
    (fun _ _ hx => S.mul_mem (S.mul_mem l.mem hx) r.mem)

theorem block_apply (i : ℤ) (x : (C.restrictedHomComplex S W V hD).X i) :
    ((block l r hD).f i x).val.val = l.val * x.val.val * r.val := rfl

theorem block_idempotent : block l r hD ≫ block l r hD = block l r hD := by
  apply Retract.idempotent_of_apply
  intro i x
  apply Subtype.ext
  apply Subtype.ext
  rw [block_apply, block_apply, ← mul_assoc, ← mul_assoc, l.idem, mul_assoc, r.idem]

/-- The Hom complex between the summands. -/
def mixedHom : CochainComplex AddCommGrpCat.{u} ℤ := Retract.fixedComplex (block l r hD)

theorem fixed_iff (i : ℤ) (x : (C.restrictedHomComplex S W V hD).X i) :
    (block l r hD).f i x = x ↔ l.val * x.val.val * r.val = x.val.val :=
  ⟨fun h => congrArg (fun y => y.val.val) h, fun h => Subtype.ext (Subtype.ext h)⟩

variable (f : Endpoint C E) (hf : Set.MapsTo f.map S T)
    (hE : E.Stable T (f.pull W) (f.pull V))

def pull (l : Projector S W) (f : Endpoint C E) (hf : Set.MapsTo f.map S T) :
    Projector T (f.pull W) where
  val := f.map l.val
  degree := f.map_mem l.degree
  mem := hf l.mem
  closed := by rw [← f.map_D W W l.degree, l.closed, map_zero]
  idem := by rw [← map_mul, l.idem]

theorem comm :
    block l r hD ≫ f.restrictedMap hf hD hE =
      f.restrictedMap hf hD hE ≫ block (l.pull f hf) (r.pull f hf) hE := by
  apply Retract.comm_of_apply
  intro i x
  apply Subtype.ext
  apply Subtype.ext
  change f.map (l.val * x.val.val * r.val) = f.map l.val * f.map x.val.val * f.map r.val
  rw [map_mul, map_mul]

def mixedMap : mixedHom l r hD ⟶ mixedHom (l.pull f hf) (r.pull f hf) hE :=
  Retract.fixedMap _ _ _ (comm l r hD f hf hE)

theorem mixedMap_apply (i : ℤ) (x : (mixedHom l r hD).X i) :
    ((mixedMap l r hD f hf hE).f i x).val.val.val = f.map x.val.val.val := rfl

/-- Homotopy invariance passes to the mixed Hom blocks. There is no
hypothesis that the chosen ambient homotopy inverse preserves the blocks. -/
theorem mixed_homotopyEquivalence
    (h : homotopyEquivalences _ _ (f.restrictedMap hf hD hE)) :
    homotopyEquivalences _ _ (mixedMap l r hD f hf hE) :=
  Retract.fixed_homotopyEquivalence _ _ _ (comm l r hD f hf hE)
    (block_idempotent l r hD) (block_idempotent _ _ hE) h

end Projector

end GlobalResolutions.TwistedPrism
