module

public import GlobalResolutions.TwistedComplex
public import Mathlib.Algebra.Ring.Subring.Basic

@[expose] public section

/-!
# Restriction of twisted Hom complexes to subrings

Normalization can be imposed on morphisms by intersecting the homogeneous
subgroups with a subring. Only the twisted differential for a chosen pair
must preserve the subring. The twisting elements themselves are allowed
to lie outside it. Stability for the two further pullbacks follows from
the gauges and their finite inverses.
-/

open CategoryTheory HomologicalComplex

noncomputable section

namespace GlobalResolutions.TwistedPrism

universe u

variable {A B : Type u} [Ring A] [Ring B] {C : Cochains A} {E : Cochains B}
  {S : Subring A} {T : Subring B} {W V : Twisting C} {W' V' : Twisting E}

def restrictTerm {X Y : AddCommGrpCat.{u}} (p : X ⟶ Y)
    (L : AddSubgroup X) (M : AddSubgroup Y) (hp : ∀ x, x ∈ L → p x ∈ M) :
    AddCommGrpCat.of L ⟶ AddCommGrpCat.of M :=
  AddCommGrpCat.ofHom ((p.hom.comp L.subtype).codRestrict M fun x => hp x.val x.property)

namespace Cochains

variable (C)

/-- Stability of the subring under the Hom differential for this pair. -/
def Stable (S : Subring A) (W V : Twisting C) : Prop :=
  ∀ ⦃m : ℤ⦄ ⦃x : A⦄, x ∈ C.grade m → x ∈ S → C.D W V m x ∈ S

/-- The elements of the homogeneous component that belong to the subring. -/
def restrictedGrade (S : Subring A) (m : ℤ) : AddSubgroup (C.grade m) :=
  S.toAddSubgroup.comap (C.grade m).subtype

/-- Restrict the ambient differential to the selected homogeneous subgroups. -/
def restrictedHomComplex (S : Subring A) (W V : Twisting C) (hD : C.Stable S W V) :
    CochainComplex AddCommGrpCat.{u} ℤ where
  X m := AddCommGrpCat.of (C.restrictedGrade S m)
  d i j := restrictTerm ((C.homComplex W V).d i j)
    (C.restrictedGrade S i) (C.restrictedGrade S j) <| by
      intro x hx
      by_cases h : (ComplexShape.up ℤ).Rel i j
      · change i + 1 = j at h
        subst j
        rw [C.homComplex_d]
        exact hD x.property hx
      · rw [(C.homComplex W V).shape i j h]
        exact S.zero_mem
  shape i j h := by
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (C := AddCommGrpCat) ((C.homComplex W V).shape i j h) x.val
  d_comp_d' i j k _ _ := by
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (C := AddCommGrpCat) ((C.homComplex W V).d_comp_d i j k) x.val

end Cochains

/-- Restrict a chain map on ambient Hom complexes component by component. -/
def restrictMap (hD : C.Stable S W V) (hE : E.Stable T W' V')
    (p : C.homComplex W V ⟶ E.homComplex W' V')
    (hp : ∀ m (x : C.grade m), x.val ∈ S → (p.f m x).val ∈ T) :
    C.restrictedHomComplex S W V hD ⟶ E.restrictedHomComplex T W' V' hE where
  f m := restrictTerm (p.f m) (C.restrictedGrade S m) (E.restrictedGrade T m) (hp m)
  comm' i j _ := by
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (C := AddCommGrpCat) (p.comm i j) x.val

private def restrictIso (hD : C.Stable S W V) (hE : E.Stable T W' V')
    (e : C.homComplex W V ≅ E.homComplex W' V')
    (hh : ∀ m (x : C.grade m), x.val ∈ S → (e.hom.f m x).val ∈ T)
    (hi : ∀ m (x : E.grade m), x.val ∈ T → (e.inv.f m x).val ∈ S) :
    C.restrictedHomComplex S W V hD ≅ E.restrictedHomComplex T W' V' hE where
  hom := restrictMap hD hE e.hom hh
  inv := restrictMap hE hD e.inv hi
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext m
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    have h := congrArg (fun p => p.f m) e.hom_inv_id
    exact ConcreteCategory.congr_hom (C := AddCommGrpCat) h x.val
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext m
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    have h := congrArg (fun p => p.f m) e.inv_hom_id
    exact ConcreteCategory.congr_hom (C := AddCommGrpCat) h x.val

/-- Pullback on subring-valued morphisms. -/
def Endpoint.restrictedMap (f : Endpoint C E) (hf : Set.MapsTo f.map S T)
    (hD : C.Stable S W V) (hE : E.Stable T (f.pull W) (f.pull V)) :
    C.restrictedHomComplex S W V hD ⟶ E.restrictedHomComplex T (f.pull W) (f.pull V) hE :=
  restrictMap hD hE (f.mapHomComplex W V) fun _ _ hx => hf hx

/-- The finite geometric series stays in any subring containing its gauge. -/
theorem Filtration.geometricInverse_mem (F : Filtration A) {u : A} (hu : u ∈ S) :
    F.geometricInverse u ∈ S :=
  S.sum_mem fun i _ => S.pow_mem (S.sub_mem S.one_mem hu) i

namespace Prism

variable {p : Endpoint C C} (P : Prism p (Endpoint.id C))

private theorem inverse_in (hW : P.U W ∈ S ∧ P.Lowers W) :
    ∃ w, Inverse C (P.U W) w ∧ w ∈ S := by
  obtain ⟨hu, F, hF⟩ := hW
  exact ⟨F.geometricInverse (P.U W), (P.gauge_inverse W F hF).1, F.geometricInverse_mem hu⟩

/-- Transport stability across the gauge isomorphism. -/
theorem stable_pull (hD : C.Stable S W V) (hW : P.U W ∈ S ∧ P.Lowers W)
    (hV : P.U V ∈ S ∧ P.Lowers V) : C.Stable S (p.pull W) (p.pull V) := by
  obtain ⟨w, hw, hws⟩ := P.inverse_in hW
  obtain ⟨v, hv, hvs⟩ := P.inverse_in hV
  intro m x hx hxs
  have hc := hw.closed (P.gauge_mem W) (P.gauge_closed W)
  have hy : conjugate w (P.U V) (C.D (p.pull W) (p.pull V) m x) ∈ S := by
    rw [← C.D_conjugate W V (p.pull W) (p.pull V) hw.degree hc
      (P.gauge_mem V) (P.gauge_closed V) hx]
    exact hD (C.conjugate_mem hw.degree (P.gauge_mem V) hx) (S.mul_mem (S.mul_mem hws hxs) hV.1)
  rw [← (hw.conjugate_inverse hv).1 (C.D (p.pull W) (p.pull V) m x)]
  exact S.mul_mem (S.mul_mem hW.1 hy) hvs

private def restrictedK (hP : Set.MapsTo P.P S S) {w : A} (hw : w ∈ C.grade 0) (hws : w ∈ S)
    (i j : ℤ) (h : (ComplexShape.up ℤ).Rel j i) :
    AddCommGrpCat.of (C.restrictedGrade S i) ⟶ AddCommGrpCat.of (C.restrictedGrade S j) :=
  AddCommGrpCat.ofHom {
    toFun := fun x => ⟨⟨P.K w x.val.val, by
      have hij : i - 1 = j := sub_eq_iff_eq_add.mpr (show j + 1 = i from h).symm
      simpa only [hij] using P.K_mem hw x.val.property⟩, S.mul_mem hws (hP x.property)⟩
    map_zero' := Subtype.ext (Subtype.ext (map_zero (P.K w)))
    map_add' x y := Subtype.ext (Subtype.ext (map_add (P.K w) x.val.val y.val.val)) }

/-- The comparison with the identity uses the restriction of the same conjugation
isomorphism and the same components `K = U_W⁻¹ P` as for unrestricted cochains. -/
theorem restricted_to_id (hp : Set.MapsTo p.map S S) (hP : Set.MapsTo P.P S S)
    (hD : C.Stable S W V) (hD' : C.Stable S (p.pull W) (p.pull V))
    (hW : P.U W ∈ S ∧ P.Lowers W) (hV : P.U V ∈ S ∧ P.Lowers V) :
    homotopyEquivalences _ _ (p.restrictedMap hp hD hD') := by
  obtain ⟨w, hw, hws⟩ := P.inverse_in hW
  obtain ⟨v, hv, hvs⟩ := P.inverse_in hV
  let e := restrictIso hD' hD (P.gaugeIso W V hw hv)
    (fun _ _ hx => S.mul_mem (S.mul_mem hws hx) hV.1)
    (fun _ _ hx => S.mul_mem (S.mul_mem hW.1 hx) hvs)
  let D := C.restrictedHomComplex S W V hD
  let k : ∀ i j, (ComplexShape.up ℤ).Rel j i → (D.X i ⟶ D.X j) :=
    P.restrictedK hP hw.degree hws
  have heq : 𝟙 D - (p.restrictedMap hp hD hD' ≫ e.hom) = Homotopy.nullHomotopicMap' k := by
    apply HomologicalComplex.Hom.ext
    funext m
    have hp₀ : (ComplexShape.up ℤ).Rel (m - 1) m := sub_add_cancel m 1
    have hn : (ComplexShape.up ℤ).Rel m (m + 1) := rfl
    rw [Homotopy.nullHomotopicMap'_f hp₀ hn k]
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val - w * p.map x.val.val * P.U V =
      P.K w (((C.homComplex W V).d m (m + 1) x.val).val) +
        ((C.homComplex W V).d (m - 1) m (k m (m - 1) hp₀ x).val).val
    erw [C.homComplex_d_apply W V (i := m) rfl x.val,
      C.homComplex_d_apply W V (sub_add_cancel m 1) (k m (m - 1) hp₀ x).val, add_comm]
    exact (P.adjusted_homotopy W V hw x.val.property).symm
  have h : Homotopy (𝟙 D) (p.restrictedMap hp hD hD' ≫ e.hom) := by
    refine Homotopy.equivSubZero.symm ?_
    rw [heq]
    exact Homotopy.nullHomotopy' k
  exact (homotopyEquivalences _ _).of_postcomp _ e.hom
    (HomotopyEquiv.ofIso e).homotopyEquivalences_hom
    ((HomotopyEquiv.refl _).homotopyEquivalences_hom.of_homotopy h)

end Prism

/-- Homotopy equivalence for a pair of twists in the presence of subring constraints
on the morphisms. Only that pair and its first pullback require stability proofs. -/
theorem Endpoint.restrictedHomotopyEquivalence (f : Endpoint C E) (g : Endpoint E C)
    (H : Prism (g.comp f) (Endpoint.id C)) (K : Prism (f.comp g) (Endpoint.id E))
    (hf : Set.MapsTo f.map S T) (hg : Set.MapsTo g.map T S)
    (hP : Set.MapsTo H.P S S) (hQ : Set.MapsTo K.P T T)
    (hD : C.Stable S W V) (hD' : E.Stable T (f.pull W) (f.pull V))
    (hW : H.U W ∈ S ∧ H.Lowers W) (hV : H.U V ∈ S ∧ H.Lowers V)
    (kW : K.U (f.pull W) ∈ T ∧ K.Lowers (f.pull W))
    (kV : K.U (f.pull V) ∈ T ∧ K.Lowers (f.pull V)) :
    homotopyEquivalences _ _ (f.restrictedMap hf hD hD') := by
  have hD'' := H.stable_pull hD hW hV
  have hD''' := K.stable_pull hD' kW kV
  have hfg := H.restricted_to_id (hg.comp hf) hP hD hD'' hW hV
  have hgf := K.restricted_to_id (hf.comp hg) hQ hD' hD''' kW kV
  exact (two_of_six (f.restrictedMap hf hD hD') (g.restrictedMap hg hD' hD'')
    (f.restrictedMap hf hD'' hD''') hfg hgf).1

end GlobalResolutions.TwistedPrism
