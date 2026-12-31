module

public import GlobalResolutions.InsertPositions
import Mathlib.Order.Fin.Tuple

@[expose] public section

/-!
# Inserting a missing axis in an increasing assignment

Fixing both the new argument and its label reduces the bijection to
one between their complements. Increasing order determines the argument
position from the labels of the shorter row.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ} {q : Fin N → ℕ}

private def splitMarked (i : Fin N) (a : Fin (N + m + 1)) (h : Fin (q i + 1)) :
    {u : Assignment (raised q i) (m + 1) // label u i (raisedPos q i h) = a} ≃
      Assignment q m := by
  let E := (raisedArgumentEquiv q i h).symm.equivCongr
    (finSumFinEquiv : (Fin N ⊕ Fin (m + 1)) ≃ Fin (N + (m + 1)))
  let M := E.subtypeEquiv (p := fun u => label u i (raisedPos q i h) = a)
    (q := fun v => v none = a) (fun _ => Iff.rfl)
  exact M.trans ((Equiv.optionSubtype a).trans
    ((Equiv.refl _).equivCongr ((finSuccAboveEquiv a).symm.trans finSumFinEquiv.symm)))

private theorem splitMarked_spec (i : Fin N) (a : Fin (N + m + 1)) (h : Fin (q i + 1))
    (u : {u : Assignment (raised q i) (m + 1) // label u i (raisedPos q i h) = a}) :
    Inserts i a (splitMarked i a h u) u.val h := by
  refine ⟨u.property, fun j b => ?_⟩
  let F := (raisedArgumentEquiv q i h).trans (u.val.trans finSumFinEquiv)
  let G := Equiv.optionSubtype a ⟨F, u.property⟩
  change label u.val j (retainPos q i h j b) =
    a.succAbove (finSumFinEquiv (finSumFinEquiv.symm ((finSuccAboveEquiv a).symm (G ⟨j, b⟩))))
  rw [Equiv.apply_symm_apply]
  exact (congrArg Subtype.val ((finSuccAboveEquiv a).apply_symm_apply (G ⟨j, b⟩))).symm

private theorem filled_spec (i : Fin N) (a : Fin (N + m + 1)) (h : Fin (q i + 1))
    (e : Assignment q m) : Inserts i a e ((splitMarked i a h).symm e).val h := by
  simpa only [Equiv.apply_symm_apply] using splitMarked_spec i a h ((splitMarked i a h).symm e)

private theorem inserts_increasing {i : Fin N} {a : Fin (N + m + 1)}
    {e : Assignment q m} {u : Assignment (raised q i) (m + 1)} {h : Fin (q i + 1)}
    (H : Inserts i a e u h) :
    Increasing u ↔ Increasing e ∧
      ∀ b : Fin (q i), b.castSucc < h ↔ (label e i b).castSucc < a := by
  constructor
  · intro hu
    refine ⟨?_, ?_⟩
    · intro j b c hbc
      have h' : label u j (retainPos q i h j b) < label u j (retainPos q i h j c) :=
        hu j (strictMono_retainPos q i h j hbc)
      rw [H.2, H.2, Fin.succAbove_lt_succAbove_iff] at h'
      exact h'
    · intro b
      have hm : StrictMono (label u i) := hu i
      rw [← h.succAbove_lt_iff_castSucc_lt, ← (strictMono_raisedPos q i).lt_iff_lt,
        ← hm.lt_iff_lt, H.1, ← retainPos_self, H.2, a.succAbove_lt_iff_castSucc_lt]
  · rintro ⟨he, hcut⟩ j
    by_cases hj : j = i
    · subst j
      have row : (fun b => label u i (raisedPos q i b)) =
          h.insertNth a (a.succAbove ∘ label e i) := by
        funext b
        rcases h.eq_self_or_eq_succAbove b with h' | ⟨k, h'⟩ <;> subst b
        · rw [Fin.insertNth_apply_same, H.1]
        · rw [Fin.insertNth_apply_succAbove, ← retainPos_self, H.2]
          rfl
      have sorted : StrictMono (fun b => label u i (raisedPos q i b)) := by
        rw [row, Fin.strictMono_insertNth_iff]
        refine ⟨a.strictMono_succAbove.comp (show StrictMono (label e i) from he i), ?_, ?_⟩
        · intro b hb
          exact (a.succAbove_lt_iff_castSucc_lt _).mpr ((hcut b).mp hb)
        · intro b hb
          exact (a.lt_succAbove_iff_le_castSucc _).mpr
            (le_of_not_gt (mt (hcut b).mpr (not_lt.mpr hb)))
      exact sorted.comp (Fin.cast_strictMono (raised_self q i))
    · have hret : StrictMono (fun b => label u j (retainPos q i h j b)) := by
        simp only [H.2]
        exact a.strictMono_succAbove.comp (show StrictMono (label e j) from he j)
      simp only [retainPos_ne h hj] at hret
      exact hret.comp (Fin.cast_strictMono (raised_ne q hj))

private def position (i : Fin N) (a : Fin (N + m + 1)) (e : SortedAssignment q m) :
    Fin (q i + 1) :=
  let S := Finset.univ.filter fun b => (label e.val i b).castSucc < a
  ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩

private theorem position_spec (i : Fin N) (a : Fin (N + m + 1)) (e : SortedAssignment q m)
    (b : Fin (q i)) :
    b.castSucc < position i a e ↔ (label e.val i b).castSucc < a := by
  let S := Finset.univ.filter fun c => (label e.val i c).castSucc < a
  have hm : StrictMono (label e.val i) := e.property i
  change b.val < S.card ↔ _
  constructor
  · intro hb
    by_contra h
    have hsub : S ⊆ Finset.Iio b := by
      intro c hc
      refine Finset.mem_Iio.mpr (hm.lt_iff_lt.mp ?_)
      exact Fin.castSucc_lt_castSucc_iff.mp
        ((Finset.mem_filter.mp hc).2.trans_le (le_of_not_gt h))
    exact (not_lt_of_ge ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio b))) hb
  · intro h
    have hsub : Finset.Iic b ⊆ S := by
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Fin.castSucc_le_castSucc_iff.mpr (hm.monotone (Finset.mem_Iic.mp hc))).trans_lt h⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    exact hc

private theorem position_unique (i : Fin N) (a : Fin (N + m + 1)) (e : SortedAssignment q m)
    (h : Fin (q i + 1))
    (he : ∀ b : Fin (q i), b.castSucc < h ↔ (label e.val i b).castSucc < a) :
    position i a e = h := by
  refine eq_of_forall_lt_iff fun b => ?_
  cases b using Fin.lastCases with
  | last => exact iff_of_false (not_lt_of_ge (Fin.le_last _)) (not_lt_of_ge (Fin.le_last _))
  | cast b => exact (position_spec i a e b).trans (he b).symm

private def insertPair (i : Fin N) (a : Fin (N + m + 1)) (e : SortedAssignment q m) :
    SortedAssignment (raised q i) (m + 1) × Fin (q i + 1) :=
  let h := position i a e
  (⟨((splitMarked i a h).symm e.val).val,
    (inserts_increasing (filled_spec i a h e.val)).mpr ⟨e.property, position_spec i a e⟩⟩, h)

private theorem insert_bijective (i : Fin N) :
    Function.Bijective (fun z : Fin (N + m + 1) × SortedAssignment q m =>
      insertPair i z.1 z.2) := by
  constructor
  · rintro ⟨a, e⟩ ⟨b, f⟩ h
    have hab : a = b :=
      (filled_spec i a (position i a e) e.val).1.symm.trans
        ((congrArg (fun y : SortedAssignment (raised q i) (m + 1) × Fin (q i + 1) =>
          label y.1.val i (raisedPos q i y.2)) h).trans
            (filled_spec i b (position i b f) f.val).1)
    subst b
    have hh : position i a e = position i a f := congrArg Prod.snd h
    have hu : ((splitMarked i a (position i a e)).symm e.val).val =
        ((splitMarked i a (position i a f)).symm f.val).val :=
      congrArg (fun z => z.1.val) h
    rw [hh] at hu
    have hef : e = f :=
      Subtype.ext ((splitMarked i a (position i a f)).symm.injective (Subtype.ext hu))
    rw [hef]
  · rintro ⟨u, h⟩
    let a := label u.val i (raisedPos q i h)
    let v : {v : Assignment (raised q i) (m + 1) // label v i (raisedPos q i h) = a} :=
      ⟨u.val, rfl⟩
    obtain ⟨hs, hcut⟩ := (inserts_increasing (splitMarked_spec i a h v)).mp u.property
    let e : SortedAssignment q m := ⟨splitMarked i a h v, hs⟩
    have hh := position_unique i a e h hcut
    refine ⟨(a, e), Prod.ext (Subtype.ext ?_) hh⟩
    change ((splitMarked i a (position i a e)).symm e.val).val = u.val
    rw [hh]
    exact congrArg Subtype.val ((splitMarked i a h).symm_apply_apply v)

theorem exists_insertEquiv (q : Fin N → ℕ) (m : ℕ) (i : Fin N) :
    ∃ E : (Fin (N + m + 1) × SortedAssignment q m) ≃
        (SortedAssignment (raised q i) (m + 1) × Fin (q i + 1)),
      ∀ a (e : SortedAssignment q m), Inserts i a e.val (E (a, e)).1.val (E (a, e)).2 := by
  refine ⟨Equiv.ofBijective (fun z => insertPair i z.1 z.2) (insert_bijective i), ?_⟩
  exact fun a e => filled_spec i a (position i a e) e.val

/-- Choose an omitted axis and a shuffle of the remaining axes, or choose
an enlarged shuffle and mark one argument of its differentiated row. -/
def insertEquiv (q : Fin N → ℕ) (m : ℕ) (i : Fin N) :
    (Fin (N + m + 1) × SortedAssignment q m) ≃
      (SortedAssignment (raised q i) (m + 1) × Fin (q i + 1)) :=
  (exists_insertEquiv q m i).choose

theorem insertEquiv_spec (i : Fin N) (a : Fin (N + m + 1)) (e : SortedAssignment q m) :
    Inserts i a e.val (insertEquiv q m i (a, e)).1.val (insertEquiv q m i (a, e)).2 :=
  (exists_insertEquiv q m i).choose_spec a e

end GlobalResolutions.Kernel.TimeShuffle.Raw
