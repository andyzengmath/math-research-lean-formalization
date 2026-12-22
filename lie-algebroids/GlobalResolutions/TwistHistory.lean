module

public import GlobalResolutions.TwistComponents
public import GlobalResolutions.TwistDegrees
public import GlobalResolutions.TwistSelection

@[expose] public section

/-!
# Histories of twisted Taylor summands

The outer index is the full tuple of insertion counts from the manuscript.
For that tuple the inner index assigns a form component at every position.
The positive profiles are exactly the top-degree candidates in the reduction
of `fullWord`. Injectivity below uses the skeleton and degrees alone.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Twist

/-- A nonempty tuple word and one positive component per slot with the
required surplus. Empty individual blocks are allowed. -/
abbrev History (d k : ℕ) :=
  Σ j : Fin (k + 1) → ℕ, Profile d (blocks j).length

variable {d k : ℕ}

namespace History

/-- The connections and higher forms are read at the block determined
by the morphisms to their right. -/
def word (h : History d k) : MarkedWord (Input k) distinguished d k where
  length := (blocks h.1).length
  slot i := (input h.1 i, h.2.val i)
  distinguished := by
    simp only [distinguished_input, card_maps, count_blocks]
  surplus := h.2.property.1

theorem pattern_word (h : History d k) :
    pattern distinguished (.inl 0) h.word.encode =
      List.ofFn (fun i => (isMap (blocks h.1) i, h.2.val i)) := by
  rw [MarkedWord.pattern_encode]
  simp only [word, distinguished_input]

/-- Projecting the code onto its morphism flags recovers all block lengths,
including adjacent morphisms with no intervening insertion. -/
theorem recover_blocks (h : History d k) :
    (pattern distinguished (.inl 0) h.word.encode).map Prod.fst = blocks h.1 := by
  rw [pattern_word, List.map_ofFn]
  exact List.ofFn_get _

theorem recover_degrees (h : History d k) :
    (pattern distinguished (.inl 0) h.word.encode).map Prod.snd = List.ofFn h.2.val := by
  rw [pattern_word, List.map_ofFn]
  rfl

/-- All histories give distinct codes, independently of their values. -/
theorem encode_injective (d k : ℕ) :
    Function.Injective (fun h : History d k => h.word.encode) := by
  rintro ⟨j, r⟩ ⟨j', r'⟩ e
  have hj : j = j' := by
    apply blocks_injective k
    exact (recover_blocks ⟨j, r⟩).symm.trans
      ((congrArg (fun c => (pattern distinguished (.inl 0) c).map Prod.fst) e).trans
        (recover_blocks ⟨j', r'⟩))
  subst j'
  have hr : r = r' := by
    apply Subtype.ext
    apply List.ofFn_injective
    exact (recover_degrees ⟨j, r⟩).symm.trans
      ((congrArg (fun c => (pattern distinguished (.inl 0) c).map Prod.snd) e).trans
        (recover_degrees ⟨j, r'⟩))
  rw [hr]

/-- Use matrix degrees in the original order for the sign. -/
def exponent (m : Fin k → ℤ) (h : History d k) : ℕ :=
  phase (fun i => (h.2.val i).val) (internalDegree h.1 m h.2.val) (chi h.1 m)

theorem exponent_sign (m : Fin k → ℤ) (h : History d k) :
    (-1 : ℝ) ^ h.exponent m =
      (-1 : ℝ) ^ conjugateSign (fun i => (h.2.val i).val) (internalDegree h.1 m h.2.val) *
        (-1 : ℝ) ^ (∑ a : Fin k, (a.val : ℤ) * (m a - 1)) :=
  insertion_phase h.1 m h.2.val

end History

/-- The family is determined by the simplex degree, arity and input degrees. -/
def histories (d : ℕ) (m : Fin k → ℤ) :
    WordFamily (History d k) (Input k) distinguished d k :=
  ⟨History.word, History.encode_injective d k, History.exponent m⟩

/-- A bijection, at the level of individual homogeneous summands, with
the selected codes that enter the factorial estimate. -/
def historyEquiv (d : ℕ) (m : Fin k → ℤ) :
    History d k ≃ Σ n, ↥(((histories d m).series (.inl 0)).words n) :=
  (histories d m).equiv (.inl 0)

end GlobalResolutions.Kernel.Twist
