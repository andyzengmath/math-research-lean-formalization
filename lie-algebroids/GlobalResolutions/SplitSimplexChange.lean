module

public import GlobalResolutions.SplitSimplex

@[expose] public section

/-!
# Parameter changes and simplex operators on the full dg maps
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE.SplitSimplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)}
    (a : SplitSimplex I N E Q P p)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : Set Y}
    {g : Y → X} (hg : SmoothParameter g R P)

def change : SplitSimplex I N E Q R p where
  base y := a.base ⟨g y, hg.maps y.property⟩
  joint := a.joint.change hg
  map := (ScalarFamily.change hg p).comp a.map
  coeff := by
    rw [functions_change a.joint hg, ← a.coeff]
    rfl
  commutes z := (congrArg (ScalarFamily.change hg p).hom (a.commutes z)).trans
    (ScalarFamily.change_commutes hg p _)

theorem change_congr {g' : Y → X} (hg' : SmoothParameter g' R P) (he : EqOn g g' R) :
    a.change hg = a.change hg' :=
  ext (funext fun y => congrArg a.base (Subtype.ext (he y.property)))
    (scalarMap_ext fun z => ScalarFamily.change_congr hg hg' he (a.map.hom z))

theorem change_id : a.change (SmoothParameter.id P) = a :=
  ext rfl (scalarMap_ext fun z => ScalarFamily.change_id (a.map.hom z))

theorem change_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : Set Z} {k : Z → Y} (hk : SmoothParameter k T R) :
    a.change (hg.comp hk) = (a.change hg).change hk :=
  ext rfl (scalarMap_ext fun z => ScalarFamily.change_comp hg hk (a.map.hom z))

def pullback (τ : SimplexMap p q) : SplitSimplex I N E Q P q where
  base x s := a.base x ⟨τ.map s, τ.mapsTo_ordered s.property⟩
  joint := a.joint.simplex τ
  map := (ScalarFamily.pullback τ P).comp a.map
  coeff := by
    rw [functions_pullback a.joint τ, ← a.coeff]
    rfl
  commutes z := (congrArg (ScalarFamily.pullback τ P).hom (a.commutes z)).trans
    (ScalarFamily.pullback_commutes τ P _)

theorem pullback_top : a.pullback (Face.top p) = a := by
  apply ext
  · funext x t
    have he : (⟨SimplexMap.map (Face.top p) t.val,
        (SimplexMap.mapsTo_ordered (Face.top p)) t.property⟩ : ordered p) = t := by
      apply Subtype.ext
      exact SimplexMap.map_top (p := p) t.val
    exact congrArg (a.base x) he
  · apply scalarMap_ext
    intro z
    change (ScalarFamily.pullback (Face.top p) P).hom (a.map.hom z) = a.map.hom z
    exact ScalarFamily.pullback_top _

theorem pullback_comp (τ : SimplexMap p q) (κ : SimplexMap q r) :
    a.pullback (τ.comp κ) = (a.pullback τ).pullback κ :=
  ext (funext fun x => funext fun t => congrArg (a.base x) (Subtype.ext (τ.map_comp κ t)))
    (scalarMap_ext fun z => ScalarFamily.pullback_comp τ κ (a.map.hom z))

theorem change_pullback (τ : SimplexMap p q) :
    (a.pullback τ).change hg = (a.change hg).pullback τ :=
  ext rfl (scalarMap_ext fun z => ScalarFamily.change_pullback hg τ (a.map.hom z))

def restrict {S : Set X} (h : S ⊆ P) : SplitSimplex I N E Q S p :=
  a.change (SmoothParameter.restrict h)

theorem restrict_trans {S T : Set X} (h : S ⊆ P) (k : T ⊆ S) :
    a.restrict (k.trans h) = (a.restrict h).restrict k :=
  a.change_comp (SmoothParameter.restrict h) (SmoothParameter.restrict k)

theorem restrict_pullback {S : Set X} (h : S ⊆ P) (τ : SimplexMap p q) :
    (a.pullback τ).restrict h = (a.restrict h).pullback τ :=
  a.change_pullback (SmoothParameter.restrict h) τ

end GlobalResolutions.Kernel.CE.SplitSimplex
