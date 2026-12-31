module

public import GlobalResolutions.RaisedArguments

@[expose] public section

/-!
# Arguments of a word with one raised degree

The enlarged argument set consists of the marked argument and the
original arguments, in their original order within each row.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N : ℕ} (q : Fin N → ℕ) (i : Fin N) (h : Fin (q i + 1))

theorem strictMono_raisedPos : StrictMono (raisedPos q i) :=
  Fin.cast_strictMono (raised_self q i).symm

theorem strictMono_retainPos (j : Fin N) : StrictMono (retainPos q i h j) := by
  intro b c hbc
  by_cases hj : j = i
  · subst j
    rw [retainPos_self, retainPos_self]
    exact strictMono_raisedPos q i (h.strictMono_succAbove hbc)
  · rw [retainPos_ne h hj, retainPos_ne h hj]
    exact Fin.cast_strictMono _ hbc

/-- The extra argument is at position h of row i. -/
def raisedArgumentEquiv :
    Option (Σ j, Fin (q j)) ≃ (Σ j, Fin (raised q i j)) := by
  have retained_ne (j : Fin N) (b : Fin (q j)) :
      (⟨j, retainPos q i h j b⟩ : Σ k, Fin (raised q i k)) ≠ ⟨i, raisedPos q i h⟩ := by
    intro he
    have hj : j = i := congrArg Sigma.fst he
    subst j
    rw [retainPos_self] at he
    exact h.succAbove_ne b ((strictMono_raisedPos q i).injective
      (sigma_mk_injective (β := fun j => Fin (raised q i j)) (i := i) he))
  let f : Option (Σ j, Fin (q j)) → (Σ j, Fin (raised q i j)) :=
    fun x => x.elim ⟨i, raisedPos q i h⟩ (fun y => ⟨y.1, retainPos q i h y.1 y.2⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | ⟨j, b⟩) (_ | ⟨k, c⟩) he
    · rfl
    · exact (retained_ne k c he.symm).elim
    · exact (retained_ne j b he).elim
    · have hj : j = k := congrArg Sigma.fst he
      subst k
      have hbc : b = c := (strictMono_retainPos q i h j).injective
        (sigma_mk_injective (β := fun j => Fin (raised q i j)) (i := j) he)
      rw [hbc]
  · rintro ⟨j, b⟩
    by_cases hj : j = i
    · subst j
      obtain ⟨c, rfl⟩ := (finCongr (raised_self q i).symm).surjective b
      rcases h.eq_self_or_eq_succAbove c with hc | ⟨a, hc⟩ <;> subst c
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, a⟩, congrArg (Sigma.mk i) (retainPos_self i h a)⟩
    · obtain ⟨a, rfl⟩ := (finCongr (raised_ne q hj).symm).surjective b
      exact ⟨some ⟨j, a⟩, congrArg (Sigma.mk j) (retainPos_ne h hj a)⟩

@[simp] theorem raisedArgumentEquiv_none :
    raisedArgumentEquiv q i h none = ⟨i, raisedPos q i h⟩ := rfl

@[simp] theorem raisedArgumentEquiv_some (j : Fin N) (b : Fin (q j)) :
    raisedArgumentEquiv q i h (some ⟨j, b⟩) = ⟨j, retainPos q i h j b⟩ := rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
