module

public import GlobalResolutions.CEHomogeneous
public import GlobalResolutions.CEGenerators

@[expose] public section

/-!
# Suspended words and the homogeneous parts over the coefficient ring

The empty word represents the unit. A word with letters in the modules
G i represents the corresponding product in their graded symmetric
algebra. Its weight adds the suspended degrees, including multiplicity.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] {G : ℕ → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

theorem Homogeneous.smul {d : ℤ} {z : Split A G} (h : Homogeneous A G d z) (a : A) :
    Homogeneous A G d (a • z) := by
  rw [Algebra.smul_def]
  simpa only [zero_add] using (Homogeneous.coeff (E := G) a).mul h

theorem homogeneous_one : Homogeneous A G 0 1 := by
  simpa only [map_one] using Homogeneous.coeff (E := G) (1 : A)

variable (A G)

/-- Weight space with its original A-action. -/
def piece (d : ℤ) : Submodule A (Split A G) where
  carrier := {x | Homogeneous A G d x}
  zero_mem' := .zero d
  add_mem' := .add
  smul_mem' a _ h := h.smul a

theorem mem_piece {d : ℤ} {x : Split A G} :
    x ∈ piece A G d ↔ Homogeneous A G d x := Iff.rfl

variable {G}

def wordValue (w : List (Σ i, G i)) : Split A G :=
  (w.map fun x => symbol A G x.1 x.2).prod

@[simp] theorem wordValue_nil : wordValue A ([] : List (Σ i, G i)) = 1 := rfl

theorem wordValue_cons (i) (x : G i) (w : List (Σ j, G j)) :
    wordValue A (⟨i, x⟩ :: w) = symbol A G i x * wordValue A w := by
  simp only [wordValue, List.map_cons, List.prod_cons]

theorem wordValue_append (v w : List (Σ i, G i)) :
    wordValue A (v ++ w) = wordValue A v * wordValue A w := by
  rw [wordValue, List.map_append, List.prod_append]
  rfl

def inputWeight (w : List (Σ i, G i)) : ℤ :=
  (w.map fun x => degree x.1).sum

theorem wordValue_homogeneous (w : List (Σ i, G i)) :
    Homogeneous A G (inputWeight w) (wordValue A w) := by
  induction w with
  | nil => exact homogeneous_one
  | cons x w h =>
    obtain ⟨i, x⟩ := x
    rw [wordValue_cons]
    simpa only [inputWeight, List.map_cons, List.sum_cons] using
      (Homogeneous.gen (A := A) (E := G) i x).mul h

end GlobalResolutions.Kernel.CE
