module

public import GlobalResolutions.AffineDuskin
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Independent coordinates of the affine nerve

Choose a root r. There is one free group element at every other vertex,
and one scalar for each increasing pair of those vertices. These
coordinates give a global smooth chart, including in degrees zero and one.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [LinearOrder V] {r : V}

namespace RootData

abbrev Other (r : V) := {i : V // i ≠ r}
abbrev Pairs (r : V) := {p : Other r × Other r // p.1 < p.2}
abbrev Parameters (r : V) := Plane × (Other r → PosAff) × (Pairs r → ℝ)
abbrev Coordinates (r : V) := Plane × (Other r → Plane) × (Pairs r → ℝ)

def independent (R : RootData r) : Parameters r :=
  (R.base, fun i => R.arrow i, fun p => R.pair p.1.1 p.1.2)

/-- Extend the independent labels by sign under interchange of the vertices. -/
def oriented (b : Pairs r → ℝ) (i j : Other r) : ℝ :=
  if h : i < j then b ⟨(i, j), h⟩ else if k : j < i then -b ⟨(j, i), k⟩ else 0

private theorem oriented_skew (b : Pairs r → ℝ) (i j : Other r) :
    oriented b j i = -oriented b i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [oriented, h, h.not_gt]
  · simp [oriented]
  · simp [oriented, h, h.not_gt]

def ofParameters (p : Parameters r) : RootData r where
  base := p.1
  arrow i := if h : i ≠ r then p.2.1 ⟨i, h⟩ else 1
  pair i j := if h : i ≠ r then
    if k : j ≠ r then oriented p.2.2 ⟨i, h⟩ ⟨j, k⟩ else 0
    else 0
  unit := by simp
  zero j := by simp
  skew i j := by
    by_cases hi : i = r
    · simp [hi]
    by_cases hj : j = r
    · simp [hj]
    simp only [dite_eq_left hi, dite_eq_left hj]
    exact oriented_skew _ _ _

theorem of_independent (R : RootData r) : ofParameters R.independent = R := by
  apply RootData.ext
  · rfl
  · funext i
    by_cases hi : i = r
    · simp [ofParameters, hi, R.unit]
    · simp [ofParameters, independent, hi]
  · funext i j
    by_cases hi : i = r
    · subst i
      simp [ofParameters, R.zero]
    by_cases hj : j = r
    · subst j
      simp [ofParameters, R.skew r i, R.zero]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [ofParameters, oriented, independent, hi, hj, h]
    · simp [ofParameters, oriented, hi, R.diagonal]
    · simp [ofParameters, oriented, independent, hi, hj, h, h.not_gt, R.skew i j]

theorem independent_of (p : Parameters r) : (ofParameters p).independent = p := by
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i
    simp [independent, ofParameters, i.property]
  · funext q
    simp [independent, ofParameters, oriented, q.1.1.property, q.1.2.property, q.property]

def parameters (r : V) : RootData r ≃ Parameters r where
  toFun := independent
  invFun := ofParameters
  left_inv := of_independent
  right_inv := independent_of

def coordinates (r : V) : RootData r ≃ Coordinates r :=
  (parameters r).trans ((Equiv.refl Plane).prodCongr
    (((Equiv.refl (Other r)).arrowCongr PosAff.coordinates).prodCongr (Equiv.refl _)))

variable [Fintype V]

theorem card_other (r : V) : Fintype.card (Other r) = Fintype.card V - 1 := by
  unfold Other
  rw [Fintype.card_subtype_compl (fun i => i = r), Fintype.card_subtype_eq]

theorem card_pairs (r : V) :
    Fintype.card (Pairs r) = (Fintype.card V - 1).choose 2 := by
  rw [← card_other r]
  unfold Pairs
  rw [Fintype.card_subtype, ← Finset.card_univ, ← Finset.card_product_filter_lt]
  rw [Finset.univ_product_univ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_iff_coordinates (R : E → RootData r) :
    Smooth R ↔ ContDiff ℝ ∞ (fun t => coordinates r (R t)) := by
  change Smooth R ↔ ContDiff ℝ ∞ (fun t =>
    ((R t).base, (fun i : Other r => PosAff.coordinates ((R t).arrow i)),
      fun p : Pairs r => (R t).pair p.1.1 p.1.2))
  constructor
  · intro h
    exact h.base.prodMk ((contDiff_pi.mpr fun i : Other r => (PosAff.smooth_iff _).mp (h.arrow i)).prodMk
      (contDiff_pi.mpr fun p : Pairs r => h.pair p.1.1 p.1.2))
  · intro h
    refine ⟨h.fst, ?_, ?_⟩
    · intro i
      by_cases hi : i = r
      · subst i
        simp only [unit]
        exact PosAff.smooth_const 1
      · exact (PosAff.smooth_iff _).mpr ((contDiff_pi.mp h.snd.fst) ⟨i, hi⟩)
    · intro i j
      by_cases hi : i = r
      · subst i
        simp only [zero]
        exact contDiff_const
      by_cases hj : j = r
      · subst j
        simp only [skew _ r i, zero, neg_zero]
        exact contDiff_const
      have hv := contDiff_pi.mp h.snd.snd
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact hv ⟨(⟨i, hi⟩, ⟨j, hj⟩), lt⟩
      · simp only [diagonal]
        exact contDiff_const
      · simp only [skew _ j i]
        exact (hv ⟨(⟨j, hj⟩, ⟨i, hi⟩), gt⟩).neg

end RootData

open RootData

def Nerve.chart (r : V) : Nerve V ≃ Coordinates r :=
  (Nerve.rootEquiv r).trans (coordinates r)

theorem Nerve.smooth_iff_chart [Fintype V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : E → Nerve V) (r : V) :
    Nerve.Smooth S ↔ ContDiff ℝ ∞ (fun t => chart r (S t)) :=
  (smooth_iff_root S r).trans (smooth_iff_coordinates _)

/-- The untruncated coordinate formula for the ordered simplices. -/
def Duskin.simplexEquiv (n : ℕ) :
    Duskin (Fin (n+1)) ≃ Plane × (Fin n → PosAff) × (Fin (n.choose 2) → ℝ) :=
  let r : Fin (n+1) := 0
  let e : Other r ≃ Fin n := Fintype.equivFinOfCardEq (by simp)
  let f : Pairs r ≃ Fin (n.choose 2) := Fintype.equivFinOfCardEq (by simp [card_pairs])
  Duskin.equivNerve.trans <| (Nerve.rootEquiv r).trans <| (parameters r).trans <|
    (Equiv.refl Plane).prodCongr
      ((e.arrowCongr (Equiv.refl PosAff)).prodCongr (f.arrowCongr (Equiv.refl ℝ)))

end GlobalResolutions.Affine
