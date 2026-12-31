module

public import GlobalResolutions.CEWordCuts
public import GlobalResolutions.CESuspendedWords
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Products of the two ordered subwords
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {G : ℕ → Type*} {n : ℕ}
variable (A : Type*) [CommRing A] [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- The generating symbol of a letter tagged with its homological slot. -/
def wordSymbol (x : Σ i, G i) : Split A G := symbol A G x.1 x.2

/-- The ordered product of the symbols, with the empty word interpreted as one. -/
def word (w : Fin n → Σ i, G i) : Split A G :=
  (List.ofFn fun j => wordSymbol A (w j)).prod

def leftWord (w : Fin n → Σ i, G i) (c : Fin n → Bool) : Split A G :=
  (List.ofFn fun j => if c j = true then wordSymbol A (w j) else 1).prod

def rightWord (w : Fin n → Σ i, G i) (c : Fin n → Bool) : Split A G :=
  (List.ofFn fun j => if c j = false then wordSymbol A (w j) else 1).prod

theorem word_snoc (w : Fin n → Σ i, G i) (x : Σ i, G i) :
    word A (Fin.snoc w x) = word A w * symbol A G x.1 x.2 := by
  simp only [word, List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

theorem leftWord_snoc (w : Fin n → Σ i, G i) (x : Σ i, G i) (c : Fin n → Bool) (b : Bool) :
    leftWord A (Fin.snoc w x) (Fin.snoc c b) =
      leftWord A w c * (if b = true then symbol A G x.1 x.2 else 1) := by
  simp only [leftWord, List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

theorem rightWord_snoc (w : Fin n → Σ i, G i) (x : Σ i, G i) (c : Fin n → Bool) (b : Bool) :
    rightWord A (Fin.snoc w x) (Fin.snoc c b) =
      rightWord A w c * (if b = false then symbol A G x.1 x.2 else 1) := by
  simp only [rightWord, List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private theorem homogeneous_prod_ofFn (u : Fin n → Split A G) (d : Fin n → ℤ)
    (hu : ∀ i, Homogeneous A G (d i) (u i)) :
    Homogeneous A G (∑ i, d i) (List.ofFn u).prod := by
  induction n with
  | zero => simpa using Homogeneous.coeff (E := G) (1 : A)
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.ofFn_succ', List.prod_concat]
    exact .mul (ih _ _ fun i => hu i.castSucc) (hu _)

theorem homogeneous_word (w : Fin n → Σ i, G i) :
    Homogeneous A G (wordWt w) (word A w) :=
  homogeneous_prod_ofFn A _ _ fun _ => .gen _ _

private theorem homogeneous_selected (w : Fin n → Σ i, G i) (c : Fin n → Bool) (b : Bool) :
    Homogeneous A G (∑ j, if c j = b then degree (w j).1 else 0)
      (List.ofFn fun j => if c j = b then wordSymbol A (w j) else 1).prod := by
  refine homogeneous_prod_ofFn A _ _ ?_
  intro j
  by_cases hj : c j = b
  · simp only [ite_eq_left hj]
    exact .gen _ _
  · simp only [ite_eq_right hj]
    simpa only [map_one] using Homogeneous.coeff (E := G) (1 : A)

theorem homogeneous_leftWord (w : Fin n → Σ i, G i) (c : Fin n → Bool) :
    Homogeneous A G (leftWt w c) (leftWord A w c) :=
  homogeneous_selected A w c true

theorem homogeneous_rightWord (w : Fin n → Σ i, G i) (c : Fin n → Bool) :
    Homogeneous A G (rightWt w c) (rightWord A w c) :=
  homogeneous_selected A w c false

end GlobalResolutions.Kernel.CE
