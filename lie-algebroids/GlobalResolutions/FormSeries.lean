module

public import GlobalResolutions.KernelTop
public import GlobalResolutions.WordLetters

@[expose] public section

/-!
# Grouped integrals of the pullback forms

At output degree d+1, the positive form degrees leave exactly d arguments
after reserving one time per letter. Each word is evaluated by the full
shuffle formula, with its sign before reduction. Only the proof of the
estimates uses an enumeration of the d surplus positions.
-/

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

open NormalSeries TimeShuffle
open WordCount.Word (extra)

/-- A finite selection at each connection count. The connection label
chooses the block at an unmarked position. The additional exponent allows
word-dependent Koszul signs in the matrix and twisted versions. -/
structure FormSeries (I L : Type*) (deg : L → ℕ) (d k a : ℕ) where
  words : ∀ n, Finset (WordCount.Word L deg (d + 1) k a n)
  connection : ∀ n (w : WordCount.Word L deg (d + 1) k a n), Fin (n + w.higher + k) → I
  phase : ∀ n, WordCount.Word L deg (d + 1) k a n → ℕ

namespace FormSeries

variable {I L E A : Type*} {deg : L → ℕ} {d k a : ℕ}
    (S : FormSeries I L deg d k a)

/-- The sign of the suspended scalar kernel plus any specified extra sign. -/
def exponent (n : ℕ) (w : WordCount.Word L deg (d + 1) k a n) : ℕ :=
  chenExponent (extra deg ∘ w.letter (S.connection n w)) + S.phase n w

/-- The d! terms obtained by assigning the cube directions. A permutation
whose assignment fails the block order has zero weight. -/
def expansion :
    Expansion (DirectionLabel d (extra (I := I) deg)) (Equiv.Perm (Fin d)) (Option Bool) L
      deg (d + 1) k a where
  words := S.words
  letter n w := label (w.letter (S.connection n w)) (w.positions (S.connection n w))
  component n w σ := weight (S.exponent n w) (attach (w.positions (S.connection n w)) σ)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
    (f : ∀ i : I ⊕ L, Coefficient E A d (extra deg i))

/-- The oriented top coefficient on the joint ordered-time and cube domain. -/
def integrand (n : ℕ) (w : WordCount.Word L deg (d + 1) k a n) (x : E)
    (t : Times (n + w.higher + k) × Times d) : A :=
  topValue (r := extra deg) f (w.letter (S.connection n w)) (S.exponent n w) x t

def integral (n : ℕ) (w : WordCount.Word L deg (d + 1) k a n) (x : E) : A :=
  ∫ t, S.integrand f n w x t ∂measure (n + w.higher + k) d

def group (n : ℕ) (x : E) : A := ∑ w ∈ S.words n, S.integral f n w x

variable [FiniteDimensional ℝ E] [CompleteSpace A]
    {U : Set E} {W : Set (E × Times (d + 1))}
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W) (hin : U ×ˢ ordered (d + 1) ⊆ W)

/-- A family of smooth measurable words representing the given joint integrands. -/
def family : Family U A L deg (d + 1) k a :=
  (S.expansion.formProducts f (signMap A) hf hin).family hU

theorem integrand_ae (n : ℕ) (w : WordCount.Word L deg (d + 1) k a n) :
    ∀ᵐ t ∂measure (n + w.higher + k) d, ∀ x,
      S.integrand f n w x t = ((S.family f hU hf hin).term n w).value x t :=
  topValue_ae (r := extra deg) f (w.letter (S.connection n w))
    (w.positions (S.connection n w)) (S.exponent n w)

theorem integral_eq (n : ℕ) (w : WordCount.Word L deg (d + 1) k a n) :
    S.integral f n w = ((S.family f hU hf hin).term n w).integral := by
  funext x
  exact integral_congr_ae ((S.integrand_ae f hU hf hin n w).mono fun _ ht => ht x)

theorem group_eq : S.group f = (S.family f hU hf hin).group := by
  funext n x
  exact Finset.sum_congr rfl fun w _ => congrFun (S.integral_eq f hU hf hin n w) x

/-- The compact-local growth condition follows on the actual sampled forms. -/
theorem controlled [Finite I] [Finite L] (hW : IsOpen W) :
    (S.family f hU hf hin).Controlled :=
  S.expansion.form_controlled f (signMap A) hf hin hW hU

end FormSeries

end GlobalResolutions.Kernel
