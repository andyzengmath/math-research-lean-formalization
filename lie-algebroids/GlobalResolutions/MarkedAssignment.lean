module

public import GlobalResolutions.MarkedBlocks

@[expose] public section

/-!
# Deleting a marked time and its unique argument

Write the argument list as the marked argument together with the
shorter list. An assignment sends that argument to its own time
exactly when it restricts to a bijection of the two complements.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n d : ℕ} {q : Fin (n + 1) → ℕ}

/-- Retain all heights and skip the marked time. -/
def liftAxis (i : Fin (n + 1)) : Fin n ⊕ Fin d → Fin (n + 1) ⊕ Fin d :=
  Sum.map i.succAbove id

theorem liftAxis_lt_iff (i : Fin (n + 1)) (u v : Fin n ⊕ Fin d) :
    finSumFinEquiv (liftAxis i u) < finSumFinEquiv (liftAxis i v) ↔
      finSumFinEquiv u < finSumFinEquiv v := by
  rcases u with u | u <;> rcases v with v | v <;>
    simp only [liftAxis, Sum.map_inl, Sum.map_inr, id_eq, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  · exact Fin.succAbove_lt_succAbove_iff
  all_goals omega

/-- Every axis except the marked time comes from one shorter axis. -/
def markedAxisEquiv (d : ℕ) (i : Fin (n + 1)) :
    Fin n ⊕ Fin d ≃ {u : Fin (n + 1) ⊕ Fin d // u ≠ .inl i} := by
  have h (v : Fin n ⊕ Fin d) : liftAxis i v ≠ .inl i := by
    rcases v with j | k
    · exact fun he => i.succAbove_ne j (Sum.inl.inj he)
    · exact Sum.inr_ne_inl
  refine Equiv.ofBijective (fun v => ⟨liftAxis i v, h v⟩) ⟨?_, ?_⟩
  · intro u v he
    exact (Sum.map_injective.mpr ⟨Fin.succAbove_right_injective, Function.injective_id⟩)
      (congrArg Subtype.val he)
  · rintro ⟨j | k, hj⟩
    · rcases i.eq_self_or_eq_succAbove j with he | ⟨l, he⟩
      · exact (hj (congrArg Sum.inl he)).elim
      · exact ⟨.inl l, Subtype.ext (congrArg Sum.inl he.symm)⟩
    · exact ⟨.inr k, rfl⟩

/-- The extra argument is the only argument in slot `i`. -/
def markedArgumentEquiv (i : Fin (n + 1)) (hi : q i = 1) (a : Fin (q i)) :
    Option (Σ k, Fin (q (i.succAbove k))) ≃ (Σ j, Fin (q j)) := by
  let f : Option (Σ k, Fin (q (i.succAbove k))) → (Σ j, Fin (q j)) :=
    fun x => x.elim ⟨i, a⟩ (fun y => ⟨i.succAbove y.1, y.2⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | ⟨j, u⟩) (_ | ⟨k, v⟩) he
    · rfl
    · exact (i.ne_succAbove k (congrArg Sigma.fst he)).elim
    · exact (i.succAbove_ne j (congrArg Sigma.fst he)).elim
    · have hjk : i.succAbove j = i.succAbove k := congrArg Sigma.fst he
      obtain rfl := Fin.succAbove_right_injective hjk
      have huv : u = v := sigma_mk_injective (β := fun l => Fin (q l)) (i := i.succAbove j) he
      rw [huv]
  · rintro ⟨j, u⟩
    rcases i.eq_self_or_eq_succAbove j with he | ⟨k, he⟩ <;> subst j
    · have hu : u = a := Fin.ext (by omega)
      exact ⟨none, by rw [hu]; rfl⟩
    · exact ⟨some ⟨k, u⟩, rfl⟩

/-- The argument at the mark and every remaining argument, exactly once. -/
theorem sum_markedArgument (i : Fin (n + 1)) (hi : q i = 1) (a : Fin (q i))
    (f : (Σ j, Fin (q j)) → ℕ) :
    ∑ x, f x = f ⟨i, a⟩ + ∑ y : Σ k, Fin (q (i.succAbove k)), f ⟨i.succAbove y.1, y.2⟩ := by
  rw [← (markedArgumentEquiv i hi a).sum_comp f, Fintype.sum_option]
  rfl

/-- Assignments using the marked time at the one-form correspond to
all assignments of the word with that one-form removed. -/
def markedEquiv (d : ℕ) (i : Fin (n + 1)) (hi : q i = 1) :
    {e : Assignment q d // TakesOwnTime e i} ≃ Assignment (q ∘ i.succAbove) d := by
  let a : Fin (q i) := ⟨0, by omega⟩
  let E := (markedArgumentEquiv i hi a).symm.equivCongr (Equiv.refl (Fin (n + 1) ⊕ Fin d))
  let M := E.subtypeEquiv (p := fun e => TakesOwnTime e i) (q := fun e => e none = .inl i)
    (fun _ => ⟨fun h => h.eq_inl hi a, fun h => ⟨a, h⟩⟩)
  exact M.trans ((Equiv.optionSubtype (Sum.inl i : Fin (n + 1) ⊕ Fin d)).trans
    ((Equiv.refl _).equivCongr (markedAxisEquiv d i).symm))

theorem markedEquiv_apply (i : Fin (n + 1)) (hi : q i = 1)
    (e : {e : Assignment q d // TakesOwnTime e i}) (k : Fin n) (a : Fin (q (i.succAbove k))) :
    e.val ⟨i.succAbove k, a⟩ = liftAxis i (markedEquiv d i hi e ⟨k, a⟩) := by
  have h : e.val ⟨i.succAbove k, a⟩ ≠ .inl i := by
    obtain ⟨u, hu⟩ := e.property
    exact fun he => i.succAbove_ne k (congrArg Sigma.fst (e.val.injective (he.trans hu.symm)))
  exact congrArg Subtype.val ((markedAxisEquiv d i).apply_symm_apply ⟨_, h⟩).symm

theorem marked_increasing (i : Fin (n + 1)) (hi : q i = 1)
    (e : {e : Assignment q d // TakesOwnTime e i}) :
    Increasing e.val ↔ Increasing (markedEquiv d i hi e) := by
  constructor
  · intro h k a b hab
    have he := h (i.succAbove k) hab
    simp only [markedEquiv_apply i hi e, liftAxis_lt_iff] at he
    exact he
  · intro h j a b hab
    rcases i.eq_self_or_eq_succAbove j with he | ⟨k, he⟩ <;> subst j
    · exact False.elim (by omega)
    · simp only [markedEquiv_apply i hi e, liftAxis_lt_iff]
      exact h k hab

end GlobalResolutions.Kernel.TimeShuffle.Raw
