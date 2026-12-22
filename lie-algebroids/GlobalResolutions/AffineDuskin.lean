module

public import GlobalResolutions.AffineNerve

@[expose] public section

/-!
# Ordered Duskin simplices

Only nondecreasing tuples occur in the ordinary nerve. Reconstruction
from the first vertex extends these data uniquely to every ordering.
The extension respects reindexing and smooth parameter families.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

@[ext] structure Duskin (V : Type*) [LinearOrder V] where
  vertex : V → Plane
  edge : ∀ i j : V, i ≤ j → PosAff
  label : ∀ i j k : V, i ≤ j → j ≤ k → ℝ
  unit : ∀ i, edge i i le_rfl = 1
  zeroLeft : ∀ i j (h : i ≤ j), label i i j le_rfl h = 0
  zeroRight : ∀ i j (h : i ≤ j), label i j j h le_rfl = 0
  target : ∀ i j (h : i ≤ j), edge i j h • vertex i = vertex j
  triangle : ∀ i j k (h : i ≤ j) (l : j ≤ k),
    edge i k (h.trans l) = edge j k l * edge i j h * boundary (vertex i) (label i j k h l)
  tetra : ∀ i j k l (h : i ≤ j) (u : j ≤ k) (v : k ≤ l),
    label j k l u v = label i j k h u + label i k l (h.trans u) v - label i j l h (u.trans v)

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

def Nerve.ordered (S : Nerve V) : Duskin V where
  vertex := S.vertex
  edge i j _ := S.edge i j
  label i j k _ _ := S.label i j k
  unit := S.unit
  zeroLeft i j _ := S.zero i j
  zeroRight i j _ := (S.root i).diagonal j
  target i j _ := S.target i j
  triangle i j k _ _ := S.triangle i j k
  tetra i j k l _ _ _ := S.tetra i j k l

namespace Duskin

def pull (S : Duskin V) (f : W →o V) : Duskin W where
  vertex i := S.vertex (f i)
  edge i j h := S.edge (f i) (f j) (f.monotone h)
  label i j k h l := S.label (f i) (f j) (f k) (f.monotone h) (f.monotone l)
  unit i := S.unit (f i)
  zeroLeft i j h := S.zeroLeft (f i) (f j) (f.monotone h)
  zeroRight i j h := S.zeroRight (f i) (f j) (f.monotone h)
  target i j h := S.target (f i) (f j) (f.monotone h)
  triangle i j k h l := S.triangle (f i) (f j) (f k) (f.monotone h) (f.monotone l)
  tetra i j k l h u v :=
    S.tetra (f i) (f j) (f k) (f l) (f.monotone h) (f.monotone u) (f.monotone v)

theorem ordered_pull (S : Nerve V) (f : W →o V) :
    (S.pull f).ordered = S.ordered.pull f := rfl

variable [OrderBot V]

/-- The ordered triangles at the first vertex determine a skew family. -/
def root (S : Duskin V) : RootData (⊥ : V) where
  base := S.vertex ⊥
  arrow i := S.edge ⊥ i bot_le
  pair i j := if h : i ≤ j then S.label ⊥ i j bot_le h else -S.label ⊥ j i bot_le (le_of_not_ge h)
  unit := S.unit ⊥
  zero j := by rw [dite_eq_left bot_le, S.zeroLeft]
  skew i j := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [dite_eq_right lt.not_ge, dite_eq_left lt.le]
    · rw [dite_eq_left le_rfl, S.zeroRight, neg_zero]
    · rw [dite_eq_left gt.le, dite_eq_right gt.not_ge, neg_neg]

theorem pair_of_le (S : Duskin V) {i j : V} (h : i ≤ j) :
    S.root.pair i j = S.label ⊥ i j bot_le h := dite_eq_left h

@[simp] theorem ordered_simplex (S : Duskin V) : S.root.simplex.ordered = S := by
  apply Duskin.ext
  · funext i
    exact S.target ⊥ i bot_le
  · funext i j hij
    change S.edge ⊥ j bot_le * boundary (S.vertex ⊥) (-S.root.pair i j) *
      (S.edge ⊥ i bot_le)⁻¹ = _
    rw [S.pair_of_le hij, S.triangle ⊥ i j bot_le hij, boundary_neg,
      mul_inv_cancel_right, mul_inv_cancel_right]
  · funext i j k hij hjk
    change S.root.pair i j + S.root.pair j k - S.root.pair i k = _
    rw [S.pair_of_le hij, S.pair_of_le hjk, S.pair_of_le (hij.trans hjk)]
    exact (S.tetra ⊥ i j k bot_le hij hjk).symm

@[simp] theorem root_ordered (S : Nerve V) : S.ordered.root = S.root ⊥ := by
  apply RootData.ext
  · rfl
  · rfl
  · funext i j
    rcases le_total i j with h | h
    · exact S.ordered.pair_of_le h
    · rw [S.ordered.root.skew j i, S.ordered.pair_of_le h, (S.root ⊥).skew j i]
      rfl

/-- Extension to every ordering and restriction to nondecreasing tuples. -/
def equivNerve : Duskin V ≃ Nerve V where
  toFun S := S.root.simplex
  invFun := Nerve.ordered
  left_inv := ordered_simplex
  right_inv S := by
    change S.ordered.root.simplex = S
    rw [root_ordered, Nerve.simplex_root]

theorem extend_pull [OrderBot W] (S : Duskin V) (f : W →o V) :
    equivNerve (S.pull f) = (equivNerve S).pull f := by
  apply equivNerve.symm.injective
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun D : Duskin V => D.pull f) S.ordered_simplex.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint smoothness of each ordered component. -/
structure Smooth (S : E → Duskin V) : Prop where
  vertex : ∀ i, ContDiff ℝ ∞ (fun t => (S t).vertex i)
  edge : ∀ i j (h : i ≤ j), PosAff.Smooth (fun t => (S t).edge i j h)
  label : ∀ i j k (h : i ≤ j) (l : j ≤ k), ContDiff ℝ ∞ (fun t => (S t).label i j k h l)

theorem smooth_iff_extend (S : E → Duskin V) :
    Smooth S ↔ Nerve.Smooth (fun t => equivNerve (S t)) := by
  constructor
  · intro h
    apply RootData.Smooth.simplex
    refine ⟨h.vertex ⊥, fun i => h.edge ⊥ i bot_le, ?_⟩
    intro i j
    rcases le_total i j with hij | hji
    · simp only [pair_of_le _ hij]
      exact h.label ⊥ i j bot_le hij
    · simp only [RootData.skew _ j i, pair_of_le _ hji]
      exact (h.label ⊥ j i bot_le hji).neg
  · intro h
    have ho : Smooth (fun t => (equivNerve (S t)).ordered) :=
      ⟨h.vertex, fun i j _ => h.edge i j, fun i j k _ _ => h.label i j k⟩
    simpa only [equivNerve, Equiv.coe_fn_mk, ordered_simplex] using ho

end Duskin
end GlobalResolutions.Affine
