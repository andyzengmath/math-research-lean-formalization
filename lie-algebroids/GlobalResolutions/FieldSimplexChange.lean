module

public import GlobalResolutions.FieldSimplex
public import GlobalResolutions.SplitSimplexChange

@[expose] public section

/-!
# Substitution on fields with their base maps

The field components pull back by the linear part of the simplex
operator in each direction. A parameter change acts on the point
of evaluation. Both operations preserve the differential tests.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.FieldSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))}
    (a : FieldSimplex I N G Q P p)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

def change : FieldSimplex I N G Q R p where
  base y := a.base ⟨g y, hg.maps y.property⟩
  joint := a.joint.change hg
  fields := familyFieldsChange G a.fields hg
  equations := (equations_iff_commutes (a.joint.change hg) G _ Q).mpr
    (familyFormMap_commutes_change a.joint G a.fields hg a.toSplit.commutes)

theorem toSplit_change : (a.change hg).toSplit = a.toSplit.change hg :=
  SplitSimplex.ext rfl (familyFormMap_change a.joint G a.fields hg)

def pullback (τ : SimplexMap p q) : FieldSimplex I N G Q P q where
  base x s := a.base x ⟨τ.map s, τ.mapsTo_ordered s.property⟩
  joint := a.joint.simplex τ
  fields := familyFieldsPullback G a.fields τ
  equations := (equations_iff_commutes (a.joint.simplex τ) G _ Q).mpr
    (familyFormMap_commutes_pullback a.joint G a.fields τ a.toSplit.commutes)

theorem toSplit_pullback (τ : SimplexMap p q) :
    (a.pullback τ).toSplit = a.toSplit.pullback τ :=
  SplitSimplex.ext rfl (familyFormMap_pullback a.joint G a.fields τ)

def restrict {S : Set X} (h : S ⊆ P) : FieldSimplex I N G Q S p :=
  a.change (SmoothParameter.restrict h)

theorem toSplit_restrict {S : Set X} (h : S ⊆ P) :
    (a.restrict h).toSplit = a.toSplit.restrict h :=
  a.toSplit_change (SmoothParameter.restrict h)

theorem change_congr {g' : Y → X} (hg' : SmoothParameter g' R P) (he : EqOn g g' R) :
    a.change hg = a.change hg' := by
  apply toSplit_injective
  rw [toSplit_change, toSplit_change, a.toSplit.change_congr hg hg' he]

theorem change_id : a.change (SmoothParameter.id P) = a := by
  apply toSplit_injective
  rw [toSplit_change, SplitSimplex.change_id]

theorem change_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : Set Z} {k : Z → Y} (hk : SmoothParameter k T R) :
    a.change (hg.comp hk) = (a.change hg).change hk := by
  apply toSplit_injective
  rw [toSplit_change, toSplit_change, toSplit_change, SplitSimplex.change_comp]

theorem pullback_top : a.pullback (Face.top p) = a := by
  apply toSplit_injective
  rw [toSplit_pullback, SplitSimplex.pullback_top]

theorem pullback_comp (τ : SimplexMap p q) (κ : SimplexMap q r) :
    a.pullback (τ.comp κ) = (a.pullback τ).pullback κ := by
  apply toSplit_injective
  rw [toSplit_pullback, toSplit_pullback, toSplit_pullback, SplitSimplex.pullback_comp]

theorem change_pullback (τ : SimplexMap p q) :
    (a.pullback τ).change hg = (a.change hg).pullback τ := by
  apply toSplit_injective
  rw [toSplit_change, toSplit_pullback, toSplit_pullback, toSplit_change,
    SplitSimplex.change_pullback]

end GlobalResolutions.Kernel.CE.FieldSimplex
