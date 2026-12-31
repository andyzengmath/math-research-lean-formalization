module

public import GlobalResolutions.Sign
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Module.LinearMap.Defs

@[expose] public section

/-!
# The split algebra on positive Chevalley–Eilenberg generators

A letter in slot i has cochain degree i + 1. In the geometric case E i
is the dual of the module of sections in homological degree i. A letter
denotes the normalized generator of Section 2. Coefficients are central.
We impose linearity separately in each slot and the signed interchange
of two letters. The indices and the number of even powers are unbounded.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

def degree (i : ℕ) : ℤ := (i : ℤ) + 1

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

def letter (i : ℕ) (x : E i) : FreeAlgebra A (Σ j, E j) :=
  FreeAlgebra.ι A ⟨i, x⟩

inductive Relation : FreeAlgebra A (Σ i, E i) → FreeAlgebra A (Σ i, E i) → Prop
  | add (i) (x y : E i) :
      Relation (letter A E i (x + y)) (letter A E i x + letter A E i y)
  | smul (i) (a : A) (x : E i) :
      Relation (letter A E i (a • x)) (a • letter A E i x)
  | swap (i j) (x : E i) (y : E j) :
      Relation (letter A E i x * letter A E j y)
        (koszul (degree i * degree j) • (letter A E j y * letter A E i x))

abbrev Split := RingQuot (Relation A E)

/-- The linear family of generating symbols in the quotient. -/
def symbol (i : ℕ) : E i →ₗ[A] Split A E where
  toFun x := RingQuot.mkAlgHom A (Relation A E) (letter A E i x)
  map_add' x y := (RingQuot.mkAlgHom_rel A (Relation.add (A := A) (E := E) i x y)).trans (map_add _ _ _)
  map_smul' a x := (RingQuot.mkAlgHom_rel A (Relation.smul (A := A) (E := E) i a x)).trans (map_smul _ _ _)

theorem symbol_mul (i j : ℕ) (x : E i) (y : E j) :
    symbol A E i x * symbol A E j y =
      koszul (degree i * degree j) • (symbol A E j y * symbol A E i x) := by
  have h := RingQuot.mkAlgHom_rel A (Relation.swap (A := A) (E := E) i j x y)
  rw [map_mul, map_zsmul, map_mul] at h
  exact h

end GlobalResolutions.Kernel.CE
