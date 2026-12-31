module

public import GlobalResolutions.RaisedArguments

@[expose] public section

/-!
# Reassembling assignments at a cut

Arguments are ordered by slot. Direction labels put both time blocks
before both height blocks. The two equivalences below realize these
different orders on the same pair of shorter assignments.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

abbrev Args {N : ℕ} (q : Fin N → ℕ) := Σ i, Fin (q i)

variable {l r a b : ℕ} (q : Fin (l + r) → ℕ)

abbrev frontDegree (i : Fin l) : ℕ := q (i.castAdd r)
abbrev backDegree (i : Fin r) : ℕ := q (i.natAdd l)

def frontArg (x : Args (frontDegree q)) : Args q := ⟨x.1.castAdd r, x.2⟩
def backArg (x : Args (backDegree q)) : Args q := ⟨x.1.natAdd l, x.2⟩

def argJoin : Args (frontDegree q) ⊕ Args (backDegree q) ≃ Args q :=
  (Equiv.sumSigmaDistrib (fun i : Fin l ⊕ Fin r => Fin (q (finSumFinEquiv i)))).symm.trans
    (Equiv.sigmaCongrLeft (β := fun i => Fin (q i)) finSumFinEquiv)

@[simp] theorem argJoin_front (x : Args (frontDegree q)) :
    argJoin q (.inl x) = frontArg q x := rfl

@[simp] theorem argJoin_back (x : Args (backDegree q)) :
    argJoin q (.inr x) = backArg q x := rfl

def frontAxis (r b : ℕ) : Fin l ⊕ Fin a → Fin (l + r) ⊕ Fin (a + b) :=
  Sum.map (Fin.castAdd r) (Fin.castAdd b)

def backAxis (l a : ℕ) : Fin r ⊕ Fin b → Fin (l + r) ⊕ Fin (a + b) :=
  Sum.map (Fin.natAdd l) (Fin.natAdd a)

def axisJoin (l r a b : ℕ) :
    (Fin l ⊕ Fin a) ⊕ (Fin r ⊕ Fin b) ≃ Fin (l + r) ⊕ Fin (a + b) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)

@[simp] theorem axisJoin_front (u : Fin l ⊕ Fin a) :
    axisJoin l r a b (.inl u) = frontAxis r b u := by cases u <;> rfl

@[simp] theorem axisJoin_back (v : Fin r ⊕ Fin b) :
    axisJoin l r a b (.inr v) = backAxis l a v := by cases v <;> rfl

variable (u : Assignment (frontDegree q) a) (v : Assignment (backDegree q) b)

/-- Assign each argument its old direction in the joint time-first list. -/
def combine : Assignment q (a + b) :=
  ((argJoin q).symm.trans (u.sumCongr v)).trans (axisJoin l r a b)

@[simp] theorem combine_front (x : Args (frontDegree q)) :
    combine q u v (frontArg q x) = frontAxis r b (u x) := by
  rw [← argJoin_front, combine, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact axisJoin_front (u x)

@[simp] theorem combine_back (x : Args (backDegree q)) :
    combine q u v (backArg q x) = backAxis l a (v x) := by
  rw [← argJoin_back, combine, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact axisJoin_back (v x)

theorem combine_injective :
    Function.Injective (fun p : Assignment (frontDegree q) a × Assignment (backDegree q) b =>
      combine q p.1 p.2) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ he
  change combine q u v = combine q u' v' at he
  apply Prod.ext <;> apply Equiv.ext <;> intro x
  · have h := Equiv.congr_fun he (frontArg q x)
    rw [combine_front, combine_front, ← axisJoin_front, ← axisJoin_front] at h
    exact Sum.inl.inj ((axisJoin l r a b).injective h)
  · have h := Equiv.congr_fun he (backArg q x)
    rw [combine_back, combine_back, ← axisJoin_back, ← axisJoin_back] at h
    exact Sum.inr.inj ((axisJoin l r a b).injective h)

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
