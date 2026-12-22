module

public import GlobalResolutions.RawPrism

@[expose] public section

/-!
# The pointed gauge and its finite inverse

For fixed coefficients in a ring with a lower degree bound, the positive
simplicial filtration on total degree zero is nilpotent. On a pointed
homotopy the value of a gauge on each vertex is precisely the unit.
-/

open CategoryTheory HomologicalComplex
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Raw

variable {X Y : SSet} {f g : X ⟶ Y}

/-- Relative homotopies in the paper have degenerate vertical edges.
Only this consequence of being relative is needed for invertibility. -/
def Pointed (H : SSet.Homotopy f g) : Prop :=
  ∀ a : X _⦋0⦌, H.toSimplicialObjectHomotopy.h 0 a = Y.σ 0 (f.app _ a)

variable (X) (R : Type*) [Ring R] [Coeff R]

/-- Level i consists of total degree zero elements vanishing below simplicial degree i. -/
def level (i : ℕ) : AddSubgroup (Cochain X R) where
  carrier := {x | x ∈ grade X R 0 ∧ ∀ (n : ℕ), n < i → ∀ σ, x.val n σ = 0}
  zero_mem' := ⟨(grade X R 0).zero_mem, fun _ _ _ => rfl⟩
  add_mem' hx hy := ⟨(grade X R 0).add_mem hx.1 hy.1, by
    intro n hn σ
    rw [Cochain.add_val, hx.2 n hn, hy.2 n hn, add_zero]⟩
  neg_mem' hx := ⟨(grade X R 0).neg_mem hx.1, by
    intro n hn σ
    rw [Cochain.neg_val, hx.2 n hn, neg_zero]⟩

/-- Each factor of positive simplicial degree lowers internal degree by at least one. -/
def filtration : TwistedPrism.Filtration (Cochain X R) where
  width := Coeff.width (R := R)
  level := level X R
  descending := by
    intro i j hij x hx
    exact ⟨hx.1, fun n hn => hx.2 n (hn.trans_le hij)⟩
  one_mem := ⟨one_mem, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  mul_mem := by
    intro i j x y hx hy
    refine ⟨by simpa only [add_zero] using mul_mem hx.1 hy.1, ?_⟩
    intro n hn σ
    rw [Cochain.mul_val]
    apply splits_eq_zero
    intro p r h
    by_cases hp : p < i
    · rw [hx.2 p hp, map_zero, zero_mul]
    · rw [hy.2 r (by omega), mul_zero]
  cutoff := by
    intro x hx
    ext n σ
    by_cases hn : n < Coeff.width (R := R) + 1
    · exact hx.2 n hn σ
    · exact val_eq_zero hx.1 (by omega) σ

variable {X R}

/-- Strict unitality on degenerate edges suffices for the degree-zero component. -/
def UnitOnEdges (V : TwistedPrism.Twisting (algebra X R)) : Prop :=
  ∀ a : X _⦋0⦌, V.r.val 1 (X.σ 0 a) = 1

theorem UnitOnEdges.pull {V : TwistedPrism.Twisting (algebra Y R)} (hV : UnitOnEdges V)
    (f : X ⟶ Y) : UnitOnEdges ((endpoint R f).pull V) := by
  intro a
  change V.r.val 1 (f.app _ (X.σ 0 a)) = 1
  rw [SSet.σ_naturality_apply, hV]

variable {H : SSet.Homotopy f g} {V : TwistedPrism.Twisting (algebra Y R)}

theorem gauge_at_vertex (hH : Pointed H) (hV : UnitOnEdges V) (a : X _⦋0⦌) :
    ((cylinder R H).U V).val 0 a = 1 := by
  change Prism.prismCochain H (V.r.val 1) a = 1
  rw [Prism.prismCochain, Prism.prism_one, hH a, hV]

theorem gauge_positive (hH : Pointed H) (hV : UnitOnEdges V) :
    (cylinder R H).U V - 1 ∈ (filtration X R).level 1 := by
  refine ⟨(grade X R 0).sub_mem ((cylinder R H).gauge_mem V) one_mem, ?_⟩
  intro n hn σ
  obtain rfl : n = 0 := by omega
  rw [Cochain.sub_val, gauge_at_vertex hH hV, Cochain.one_val_zero, sub_self]

/-- The finite polynomial inverse and both closedness statements from Lemma 8.2. -/
theorem pointed_gauge (hH : Pointed H) (hV : UnitOnEdges V) :
    let U := (cylinder R H).U V
    let Q := (filtration X R).geometricInverse U
    TwistedPrism.Inverse (algebra X R) U Q ∧
      (algebra X R).D ((endpoint R f).pull V) ((endpoint R g).pull V) 0 U = 0 ∧
      (algebra X R).D ((endpoint R g).pull V) ((endpoint R f).pull V) 0 Q = 0 := by
  have hv := (cylinder R H).gauge_inverse V (filtration X R) (gauge_positive hH hV)
  exact ⟨hv.1, (cylinder R H).gauge_closed V, hv.2⟩

theorem lowers (hH : Pointed H) (hV : UnitOnEdges V) :
    (cylinder R H).Lowers V := ⟨filtration X R, gauge_positive hH hV⟩

/-- Homotopy invariance for unrestricted cochains. Only the edge unit is
needed here. Restriction to normalized morphisms uses the higher unit laws. -/
theorem homotopyEquivalence (f : X ⟶ Y) (g : Y ⟶ X)
    {H : SSet.Homotopy (g ≫ f) (𝟙 Y)} {K : SSet.Homotopy (f ≫ g) (𝟙 X)}
    (hH : Pointed H) (hK : Pointed K)
    {W V : TwistedPrism.Twisting (algebra Y R)} (hW : UnitOnEdges W) (hV : UnitOnEdges V) :
    homotopyEquivalences _ _ ((endpoint R f).mapHomComplex W V) :=
  (endpoint R f).homotopyEquivalence (endpoint R g) (cylinder R H) (cylinder R K) W V
    (lowers hH hW) (lowers hH hV) (lowers hK (hW.pull f)) (lowers hK (hV.pull f))

end GlobalResolutions.Raw
