module

public import GlobalResolutions.PlotOperations

@[expose] public section

/-!
# Pullback equivalences subject to plot conditions

For a common graded coefficient model, the prism, the finite inverse
and the adjusted homotopy preserve both normalization and regularity
in the prescribed frames. This is the Hom-complex and closed-isomorphism
argument of Theorem 8.3 with these coefficient data.
-/

open CategoryTheory HomologicalComplex
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Raw.Plots

universe u v

variable {R : Type v} [Ring R] [Coeff R] {D : Tests R} {X Y : SSet.{u}}
    {P : Plots D X} {Q : Plots D Y} {f : X ⟶ Y} {g : Y ⟶ X}

/-- The actual chain map on normalized regular cochains from V to W. -/
def pullHom (hf : P.Maps Q f) {W V : TwistedPrism.Twisting (algebra Y R)}
    (hW : Q.Admissible W) (hV : Q.Admissible V) :=
  (endpoint R f).restrictedMap hf.on_morphisms (stable hW hV) (stable (hW.pull hf) (hV.pull hf))

/-- Pullback along a pointed equivalence is a chain homotopy equivalence. -/
theorem homotopyEquivalence (hf : P.Maps Q f) (hg : Q.Maps P g)
    {H : SSet.Homotopy (g ≫ f) (𝟙 Y)} {K : SSet.Homotopy (f ≫ g) (𝟙 X)}
    (hy : Q.Cylinder Q H) (hx : P.Cylinder P K) (hH : Pointed H) (hK : Pointed K)
    {W V : TwistedPrism.Twisting (algebra Y R)} (hW : Q.Admissible W) (hV : Q.Admissible V) :
    homotopyEquivalences _ _ (pullHom hf hW hV) := by
  have hw := hW.pull hf
  have hv := hV.pull hf
  exact (endpoint R f).restrictedHomotopyEquivalence (endpoint R g)
    (cylinder R H) (cylinder R K) hf.on_morphisms hg.on_morphisms
    hy.on_morphisms hx.on_morphisms (stable hW hV) (stable hw hv)
    ⟨hy.gauge hW, lowers hH hW.unit.1⟩ ⟨hy.gauge hV, lowers hH hV.unit.1⟩
    ⟨hx.gauge hw, lowers hK hw.unit.1⟩ ⟨hx.gauge hv, lowers hK hv.unit.1⟩

/-- In particular any degreewise additive functor preserves this equivalence. -/
theorem map_equivalence {A : Type*} [Category* A] [Preadditive A]
    (L : AddCommGrpCat.{max u v} ⥤ A) [L.Additive]
    (hf : P.Maps Q f) (hg : Q.Maps P g)
    {H : SSet.Homotopy (g ≫ f) (𝟙 Y)} {K : SSet.Homotopy (f ≫ g) (𝟙 X)}
    (hy : Q.Cylinder Q H) (hx : P.Cylinder P K) (hH : Pointed H) (hK : Pointed K)
    {W V : TwistedPrism.Twisting (algebra Y R)} (hW : Q.Admissible W) (hV : Q.Admissible V) :
    homotopyEquivalences _ _ ((L.mapHomologicalComplex _).map (pullHom hf hW hV)) :=
  L.homotopyEquivalences_mapHomologicalComplex_map _ (homotopyEquivalence hf hg hy hx hH hK hW hV)

/-- A single pointed homotopy suffices for essential surjectivity. The gauge
and its inverse are both closed, normalized and regular in all frames. -/
theorem in_essential_image (hf : P.Maps Q f) (hg : Q.Maps P g)
    {K : SSet.Homotopy (f ≫ g) (𝟙 X)} (hx : P.Cylinder P K) (hK : Pointed K)
    {V : TwistedPrism.Twisting (algebra X R)} (hV : P.Admissible V) :
    ∃ W : TwistedPrism.Twisting (algebra Y R), Q.Admissible W ∧ P.Admissible ((endpoint R f).pull W) ∧
      ∃ U M : Cochain X R, U ∈ P.morphisms ∧ M ∈ P.morphisms ∧
        U ∈ grade X R 0 ∧ TwistedPrism.Inverse (algebra X R) U M ∧
        (algebra X R).D ((endpoint R f).pull W) V 0 U = 0 ∧
        (algebra X R).D V ((endpoint R f).pull W) 0 M = 0 := by
  let c := cylinder R K
  exact ⟨(endpoint R g).pull V, hV.pull hg, (hV.pull hg).pull hf, c.U V, (filtration X R).geometricInverse (c.U V),
    hx.gauge hV, (filtration X R).geometricInverse_mem (hx.gauge hV), c.gauge_mem V,
    pointed_gauge hK hV.unit.1⟩

/-- Pullback preserves any pointwise condition on the two internal
differentials and the edge transport, for example being a quasi-isomorphism. -/
def EdgeCondition (V : TwistedPrism.Twisting (algebra X R)) (L : R → R → R → Prop) : Prop :=
  ∀ σ : X _⦋1⦌, L (V.r.val 0 (X.δ 1 σ)) (V.r.val 0 (X.δ 0 σ)) (V.r.val 1 σ)

theorem EdgeCondition.pull {V : TwistedPrism.Twisting (algebra Y R)}
    {L : R → R → R → Prop} (hV : EdgeCondition V L) (f : X ⟶ Y) :
    EdgeCondition ((endpoint R f).pull V) L := by
  intro σ
  change L (V.r.val 0 (f.app _ (X.δ 1 σ))) (V.r.val 0 (f.app _ (X.δ 0 σ))) (V.r.val 1 (f.app _ σ))
  rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply]
  exact hV _

end GlobalResolutions.Raw.Plots
