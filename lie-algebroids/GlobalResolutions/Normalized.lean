module

public import GlobalResolutions.Degeneracy
public import GlobalResolutions.Pointed
public import GlobalResolutions.RestrictedComplex

@[expose] public section

/-!
# Homotopy invariance with normalized cochains

Proposition 7.3 and Theorem 8.3 for twisting cochains on simplicial sets with fixed
graded coefficients. The underlying modules can be finite weighted free
modules, as in MatrixCoeff. No Kan condition is used. The two pointed
homotopies are independent.
-/

open CategoryTheory HomologicalComplex
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Raw

universe u v

variable {X Y : SSet.{u}} {R : Type v} [Ring R] [Coeff R]

/-- The subring cut out by all positive-degree degeneracies. -/
def normalized (X : SSet.{u}) (R : Type v) [Ring R] [Coeff R] : Subring (Cochain X R) where
  carrier := {x | x.Normalized}
  zero_mem' _ _ _ := rfl
  one_mem' _ _ _ := rfl
  add_mem' hx hy := by
    intro n i σ
    rw [Cochain.add_val, hx n i σ, hy n i σ, add_zero]
  neg_mem' hx := by
    intro n i σ
    rw [Cochain.neg_val, hx n i σ, neg_zero]
  mul_mem' := Cochain.Normalized.mul

/-- The twisted differential preserves normalization, including on a degenerate edge
where the front and back units occur simultaneously. -/
theorem normalized_stable {W V : TwistedPrism.Twisting (algebra X R)}
    (hW : W.r.StrictUnit) (hV : V.r.StrictUnit) :
    (algebra X R).Stable (normalized X R) W V := by
  intro m x hx hn
  change x ∈ grade X R m at hx
  change x.Normalized at hn
  intro n i σ
  change (differential x + W.r * x - koszul m • (x * V.r)).val (n + 1) (X.σ i σ) = 0
  rw [Cochain.sub_val, Cochain.add_val, Cochain.smul_val, differential_succ,
    hW.mul_normalized hn, hn.mul_strictUnit hV, twist_apply 1 (hx n σ), Nat.cast_one, mul_one]
  simpa only [show (n : ℤ) + (m - n) = m by omega] using
    Prism.innerCochain_unit_cancel (m - n) (x.val n) (hn.component n) i σ

theorem pullback_normalized (f : X ⟶ Y) :
    Set.MapsTo (endpoint R f).map (normalized Y R) (normalized X R) := by
  intro x hx n i σ
  change x.val (n + 1) (f.app _ (X.σ i σ)) = 0
  rw [SSet.σ_naturality_apply]
  exact hx n i _

theorem pull_strictUnit (f : X ⟶ Y) {V : TwistedPrism.Twisting (algebra Y R)}
    (hV : V.r.StrictUnit) : ((endpoint R f).pull V).r.StrictUnit := by
  refine ⟨UnitOnEdges.pull hV.1 f, ?_⟩
  intro n i σ
  change V.r.val (n + 2) (f.app _ (X.σ i σ)) = 0
  rw [SSet.σ_naturality_apply, hV.2]

variable {f g : X ⟶ Y} {H : SSet.Homotopy f g}

theorem prism_normalized (H : SSet.Homotopy f g) :
    Set.MapsTo (cylinder R H).P (normalized Y R) (normalized X R) :=
  fun _ hx n => Prism.prismCochain_normalized H _ (hx (n + 1))

theorem gauge_normalized (H : SSet.Homotopy f g) {V : TwistedPrism.Twisting (algebra Y R)}
    (hV : V.r.StrictUnit) : (cylinder R H).U V ∈ normalized X R :=
  fun n => Prism.prismCochain_normalized H _ (hV.2 n)

/-- Normalized gauges and finite inverses give closed isomorphisms of objects. -/
theorem closed_gauge (hH : Pointed H) {V : TwistedPrism.Twisting (algebra Y R)}
    (hV : V.r.StrictUnit) :
    let U := (cylinder R H).U V
    let Q := (filtration X R).geometricInverse U
    U ∈ normalized X R ∧ Q ∈ normalized X R ∧
      U ∈ grade X R 0 ∧ TwistedPrism.Inverse (algebra X R) U Q ∧
      (algebra X R).D ((endpoint R f).pull V) ((endpoint R g).pull V) 0 U = 0 ∧
      (algebra X R).D ((endpoint R g).pull V) ((endpoint R f).pull V) 0 Q = 0 := by
  have hU := gauge_normalized H hV
  refine ⟨hU, ?_, (cylinder R H).gauge_mem V, pointed_gauge hH hV.1⟩
  exact (normalized X R).sum_mem fun i _ =>
    (normalized X R).pow_mem ((normalized X R).sub_mem (normalized X R).one_mem hU) i

/-- Pullback on the normalized twisted Hom complex. -/
def pullHom (f : X ⟶ Y) {W V : TwistedPrism.Twisting (algebra Y R)}
    (hW : W.r.StrictUnit) (hV : V.r.StrictUnit) :=
  (endpoint R f).restrictedMap (pullback_normalized f) (normalized_stable hW hV)
    (normalized_stable (pull_strictUnit f hW) (pull_strictUnit f hV))

/-- The chain homotopy equivalence of Theorem 8.3 for fixed graded coefficients.
The two inverse homotopies need only have degenerate vertical edges. -/
theorem normalized_homotopyEquivalence (f : X ⟶ Y) (g : Y ⟶ X)
    {H : SSet.Homotopy (g ≫ f) (𝟙 Y)} {K : SSet.Homotopy (f ≫ g) (𝟙 X)}
    (hH : Pointed H) (hK : Pointed K)
    {W V : TwistedPrism.Twisting (algebra Y R)} (hW : W.r.StrictUnit) (hV : V.r.StrictUnit) :
    homotopyEquivalences _ _ (pullHom f hW hV) := by
  have hw := pull_strictUnit f hW
  have hv := pull_strictUnit f hV
  exact (endpoint R f).restrictedHomotopyEquivalence (endpoint R g)
    (cylinder R H) (cylinder R K) (pullback_normalized f) (pullback_normalized g)
    (prism_normalized H) (prism_normalized K)
    (normalized_stable hW hV) (normalized_stable hw hv)
    ⟨gauge_normalized H hW, lowers hH hW.1⟩ ⟨gauge_normalized H hV, lowers hH hV.1⟩
    ⟨gauge_normalized K hw, lowers hK hw.1⟩ ⟨gauge_normalized K hv, lowers hK hv.1⟩

/-- Every strictly unital twisting cochain is connected to an object in
the image by a closed degree-zero morphism with a closed strict inverse. -/
theorem in_essential_image (f : X ⟶ Y) (g : Y ⟶ X)
    {K : SSet.Homotopy (f ≫ g) (𝟙 X)} (hK : Pointed K)
    {V : TwistedPrism.Twisting (algebra X R)} (hV : V.r.StrictUnit) :
    ∃ W : TwistedPrism.Twisting (algebra Y R), W.r.StrictUnit ∧
      ∃ U Q : Cochain X R, U ∈ normalized X R ∧ Q ∈ normalized X R ∧
        U ∈ grade X R 0 ∧ TwistedPrism.Inverse (algebra X R) U Q ∧
        (algebra X R).D ((endpoint R f).pull W) V 0 U = 0 ∧
        (algebra X R).D V ((endpoint R f).pull W) 0 Q = 0 :=
  ⟨(endpoint R g).pull V, pull_strictUnit g hV, (cylinder R K).U V,
    (filtration X R).geometricInverse ((cylinder R K).U V), closed_gauge hK hV⟩

end GlobalResolutions.Raw
