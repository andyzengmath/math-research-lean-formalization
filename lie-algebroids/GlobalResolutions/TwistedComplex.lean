module

public import GlobalResolutions.TwistedPrism
public import GlobalResolutions.TwoOfSix
public import Mathlib.Algebra.Category.Grp.Preadditive

@[expose] public section

/-!
# Hom complexes of twisting cochains

The homogeneous additive subgroups carry the twisted differential. Pullbacks
and conjugations act by chain maps. A prism yields an actual chain homotopy
between one pullback and the other followed by conjugation. The lowering
assumptions of Theorem 8.3 are local to the chosen pair and its pullback.
-/

open CategoryTheory HomologicalComplex

noncomputable section

namespace GlobalResolutions.TwistedPrism

universe u

variable {A B R : Type u} [Ring A] [Ring B] [Ring R]
  {C : Cochains A} {E : Cochains B} {T : Cochains R}

/-- Restrict an additive map to its homogeneous source and target. -/
def onGrade {i j : ℤ} (p : A →+ B)
    (hp : ∀ {x : A}, x ∈ C.grade i → p x ∈ E.grade j) :
    AddCommGrpCat.of (C.grade i) ⟶ AddCommGrpCat.of (E.grade j) :=
  AddCommGrpCat.ofHom ((p.comp (C.grade i).subtype).codRestrict (E.grade j) fun x => hp x.property)

namespace Cochains

variable (C)

def homDifferential (W V : Twisting C) (i : ℤ) :
    AddCommGrpCat.of (C.grade i) ⟶ AddCommGrpCat.of (C.grade (i + 1)) :=
  onGrade (C.D W V i) (fun hx => C.D_mem W V hx)

/-- The cochain complex of morphisms from `V` to `W`. -/
def homComplex (W V : Twisting C) : CochainComplex AddCommGrpCat.{u} ℤ :=
  CochainComplex.of (fun i => AddCommGrpCat.of (C.grade i)) (C.homDifferential W V) <| by
    intro i
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (C.D_sq W V x.property)

theorem homComplex_d (W V : Twisting C) (i : ℤ) :
    (C.homComplex W V).d i (i + 1) = C.homDifferential W V i :=
  CochainComplex.of_d (fun m => AddCommGrpCat.of (C.grade m)) (C.homDifferential W V) i

theorem homComplex_d_apply (W V : Twisting C) {i j : ℤ} (h : i + 1 = j) (x : C.grade i) :
    ((C.homComplex W V).d i j x).1 = C.D W V i x := by
  subst j
  rw [homComplex_d]
  rfl

/-- A degree-preserving additive map commuting with `D` on each homogeneous subgroup. -/
def chainMap (W V : Twisting C) (W' V' : Twisting E) (p : A →+ B)
    (hp : ∀ {i : ℤ} {x : A}, x ∈ C.grade i → p x ∈ E.grade i)
    (hd : ∀ {i : ℤ} {x : A}, x ∈ C.grade i → p (C.D W V i x) = E.D W' V' i (p x)) :
    C.homComplex W V ⟶ E.homComplex W' V' where
  f i := onGrade p (fun hx => hp hx)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [C.homComplex_d, E.homComplex_d]
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (hd x.property).symm

def conjugation (W V W' V' : Twisting C) {l r : A}
    (hl : l ∈ C.grade 0) (hcl : C.D W W' 0 l = 0)
    (hr : r ∈ C.grade 0) (hcr : C.D V' V 0 r = 0) :
    C.homComplex W' V' ⟶ C.homComplex W V :=
  C.chainMap W' V' W V (conjugate l r) (fun hx => C.conjugate_mem hl hr hx)
    (fun hx => (C.D_conjugate W V W' V' hl hcl hr hcr hx).symm)

end Cochains

namespace Endpoint

def id (C : Cochains A) : Endpoint C C where
  map := RingHom.id A
  map_mem hx := hx
  map_δ _ := rfl

def comp (g : Endpoint E T) (f : Endpoint C E) : Endpoint C T where
  map := g.map.comp f.map
  map_mem hx := g.map_mem (f.map_mem hx)
  map_δ hx := (congrArg g.map (f.map_δ hx)).trans (g.map_δ (f.map_mem hx))

@[simp] theorem pull_id (V : Twisting C) : (id C).pull V = V := rfl

@[simp] theorem pull_comp (g : Endpoint E T) (f : Endpoint C E) (V : Twisting C) :
    (g.comp f).pull V = g.pull (f.pull V) := rfl

/-- Endpoint pullback on the entire Hom complex. -/
def mapHomComplex (f : Endpoint C E) (W V : Twisting C) :
    C.homComplex W V ⟶ E.homComplex (f.pull W) (f.pull V) :=
  C.chainMap W V (f.pull W) (f.pull V) f.map.toAddMonoidHom (fun hx => f.map_mem hx)
    (fun hx => f.map_D W V hx)

@[simp] theorem mapHomComplex_id (W V : Twisting C) :
    (id C).mapHomComplex W V = 𝟙 (C.homComplex W V) := rfl

theorem mapHomComplex_comp (g : Endpoint E T) (f : Endpoint C E) (W V : Twisting C) :
    (g.comp f).mapHomComplex W V =
      f.mapHomComplex W V ≫ g.mapHomComplex (f.pull W) (f.pull V) := rfl

end Endpoint

namespace Prism

variable {f g : Endpoint C E} (H : Prism f g)

/-- Conjugation by the two gauges gives a strict isomorphism of the twisted Hom complexes. -/
def gaugeIso (W V : Twisting C) {w v : B} (hw : Inverse E (H.U W) w)
    (hv : Inverse E (H.U V) v) :
    E.homComplex (f.pull W) (f.pull V) ≅ E.homComplex (g.pull W) (g.pull V) where
  hom := E.conjugation (g.pull W) (g.pull V) (f.pull W) (f.pull V)
    hw.degree (hw.closed (H.gauge_mem W) (H.gauge_closed W)) (H.gauge_mem V) (H.gauge_closed V)
  inv := E.conjugation (f.pull W) (f.pull V) (g.pull W) (g.pull V)
    (H.gauge_mem W) (H.gauge_closed W) hv.degree (hv.closed (H.gauge_mem V) (H.gauge_closed V))
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext ((hw.conjugate_inverse hv).1 x.val)
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext ((hw.conjugate_inverse hv).2 x.val)

/-- The homotopy has components `K x = w * P x` from degree `i` to `i - 1`. -/
def homotopy (W V : Twisting C) {w v : B} (hw : Inverse E (H.U W) w)
    (hv : Inverse E (H.U V) v) :
    Homotopy (g.mapHomComplex W V) (f.mapHomComplex W V ≫ (H.gaugeIso W V hw hv).hom) := by
  let k : ∀ i j, (ComplexShape.up ℤ).Rel j i →
      ((C.homComplex W V).X i ⟶ (E.homComplex (g.pull W) (g.pull V)).X j) :=
    fun i j h => onGrade (H.K w) <| by
      intro x hx
      have h' : i - 1 = j := sub_eq_iff_eq_add.mpr (show j + 1 = i from h).symm
      simpa only [h'] using H.K_mem hw.degree hx
  refine Homotopy.equivSubZero.symm ?_
  have heq : g.mapHomComplex W V - (f.mapHomComplex W V ≫ (H.gaugeIso W V hw hv).hom) =
      Homotopy.nullHomotopicMap' k := by
    apply HomologicalComplex.Hom.ext
    funext m
    have hp : (ComplexShape.up ℤ).Rel (m - 1) m := sub_add_cancel m 1
    have hn : (ComplexShape.up ℤ).Rel m (m + 1) := rfl
    rw [Homotopy.nullHomotopicMap'_f hp hn k]
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    change g.map x.val - w * f.map x.val * H.U V =
      H.K w (((C.homComplex W V).d m (m + 1) x).val) +
        ((E.homComplex (g.pull W) (g.pull V)).d (m - 1) m (k m (m - 1) hp x)).val
    erw [C.homComplex_d_apply W V (i := m) rfl x,
      E.homComplex_d_apply (g.pull W) (g.pull V) (sub_add_cancel m 1) (k m (m - 1) hp x),
      add_comm]
    exact (H.adjusted_homotopy W V hw x.property).symm
  rw [heq]
  exact Homotopy.nullHomotopy' k

/-- The positive part of this gauge lowers internal degree in a bounded filtration. -/
def Lowers (W : Twisting C) : Prop :=
  ∃ F : Filtration B, H.U W - 1 ∈ F.level 1

/-- A prism to the identity suffices for a homotopy equivalence on this pair. -/
theorem to_id_equivalence {p : Endpoint C C} (P : Prism p (Endpoint.id C)) (W V : Twisting C)
    (hW : P.Lowers W) (hV : P.Lowers V) :
    homotopyEquivalences _ _ (p.mapHomComplex W V) := by
  obtain ⟨F, hF⟩ := hW
  obtain ⟨G, hG⟩ := hV
  have hw := (P.gauge_inverse W F hF).1
  have hv := (P.gauge_inverse V G hG).1
  let e := P.gaugeIso W V hw hv
  have h : Homotopy (𝟙 (C.homComplex W V)) (p.mapHomComplex W V ≫ e.hom) :=
    P.homotopy W V hw hv
  exact (homotopyEquivalences _ _).of_postcomp _ e.hom
    (HomotopyEquiv.ofIso e).homotopyEquivalences_hom
    ((HomotopyEquiv.refl _).homotopyEquivalences_hom.of_homotopy h)

end Prism

/-- The Hom-complex conclusion of Theorem 8.3 for two independently pointed composites. -/
theorem Endpoint.homotopyEquivalence (f : Endpoint C E) (g : Endpoint E C)
    (H : Prism (g.comp f) (Endpoint.id C)) (K : Prism (f.comp g) (Endpoint.id E))
    (W V : Twisting C) (hW : H.Lowers W) (hV : H.Lowers V)
    (kW : K.Lowers (f.pull W)) (kV : K.Lowers (f.pull V)) :
    homotopyEquivalences _ _ (f.mapHomComplex W V) := by
  have hfg := H.to_id_equivalence W V hW hV
  have hgf := K.to_id_equivalence (f.pull W) (f.pull V) kW kV
  rw [Endpoint.mapHomComplex_comp] at hfg hgf
  exact (two_of_six _ _ _ hfg hgf).1

end GlobalResolutions.TwistedPrism
