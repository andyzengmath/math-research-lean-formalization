module

public import HomDescent.ModuleMaps
public import Mathlib.Topology.DenseEmbedding

/-!
# Naturality of the represented projection

The module projection has dense range. Equality of continuous operators
on projected vectors therefore determines their values on the completion.
Faithfulness of completed evaluation turns this into equality in total Hom.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {Obj : Type*} {A B : DGFamily Obj}
  {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K] {D : Curved.Coefficients K}
  {K' : Type*} [Ring K'] [Algebra ℂ K'] [TopologicalSpace K'] {D' : Curved.Coefficients K'}

/-- It suffices that values on a family of test vectors jointly detect zero in total Hom. -/
theorem HomRealization.eval_injective_of_separates (L : HomRealization B D')
    (U V : Obj) {ι : Type*} (v : ι → L.Space U)
    (separates : ∀ f : B.Hom U V, (∀ i, L.eval U V f (v i) = 0) → f = 0) :
    Function.Injective (L.eval U V) := by
  intro f g h
  apply sub_eq_zero.mp
  apply separates
  intro i
  rw [map_sub, h, sub_self, zero_apply]

/-- The module and Hom coordinate projections commute on every smooth vector. -/
structure ModuleProjection (S : HomRealization A D) (L : HomRealization B D') where
  vector : ∀ U, S.Space U →L[ℂ] L.Space U
  dense : ∀ U, DenseRange (vector U)
  hausdorff : ∀ U, T2Space (L.Space U)
  faithful : ∀ U V, Function.Injective (L.eval U V)
  proj : ∀ U V, A.Hom U V →L[ℂ] B.Hom U V
  eval_proj : ∀ {U V} (f : A.Hom U V) (x : S.Space U),
    L.eval U V (proj U V f) (vector U x) = vector V (S.eval U V f x)

namespace ModuleProjection

variable {S : HomRealization A D} {L : HomRealization B D'} (p : ModuleProjection S L)
  {U V W : Obj}

theorem operator_ext {f g : L.Space U →L[ℂ] L.Space V}
    (h : ∀ x, f (p.vector U x) = g (p.vector U x)) : f = g := by
  let _ : T2Space (L.Space V) := p.hausdorff V
  have eq : ⇑f = ⇑g := (p.dense U).equalizer f.continuous g.continuous (funext h)
  exact ContinuousLinearMap.ext (congrFun eq)

theorem coordinate_ext {f g : B.Hom U V}
    (h : ∀ x, L.eval U V f (p.vector U x) = L.eval U V g (p.vector U x)) : f = g :=
  p.faithful U V (p.operator_ext h)

theorem map_id (U : Obj) : p.proj U U (A.identity U) = B.identity U := by
  apply p.coordinate_ext
  intro x
  rw [p.eval_proj, S.eval_id, L.eval_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

theorem map_comp (g : A.Hom V W) (f : A.Hom U V) :
    p.proj U W (A.comp g f) = B.comp (p.proj V W g) (p.proj U V f) := by
  apply p.coordinate_ext
  intro x
  rw [p.eval_proj, S.eval_comp, L.eval_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, p.eval_proj, p.eval_proj]

/-- The identity and composition laws required by descent follow from evaluation. -/
def toHomProjection : HomProjection A B where
  proj := p.proj
  map_id := p.map_id
  map_comp := p.map_comp

/-- The scalar extension equation on the image of the smooth module. -/
def Extends (f : S.Space U →L[ℂ] S.Space V) (g : L.Space U →L[ℂ] L.Space V) : Prop :=
  ∀ x, g (p.vector U x) = p.vector V (f x)

variable (hs : S.Identifies)

/-- Evaluate the projected coordinates of a homogeneous map of any degree. -/
def onOperator {n : ℤ} (f : (S.conn U).hom (S.conn V) n) : L.Space U →L[ℂ] L.Space V :=
  L.eval U V (p.proj U V (S.encode hs f).val)

theorem onOperator_extends {n : ℤ} (f : (S.conn U).hom (S.conn V) n) :
    p.Extends f.val (p.onOperator hs f) := by
  intro x
  rw [onOperator, p.eval_proj, S.eval_encode]

theorem onOperator_unique {n : ℤ} (f : (S.conn U).hom (S.conn V) n)
    (g : L.Space U →L[ℂ] L.Space V) (hg : p.Extends f.val g) :
    p.onOperator hs f = g :=
  p.operator_ext fun x ↦ (p.onOperator_extends hs f x).trans (hg x).symm

theorem onOperator_degree (c : p.toHomProjection.Compares U V)
    {n : ℤ} (f : (S.conn U).hom (S.conn V) n) :
    p.onOperator hs f ∈ (L.conn U).hom (L.conn V) n := by
  have h := c.proj_degree n _ (S.encode hs f).property
  rw [add_zero] at h
  exact L.eval_degree h

/-- In degree zero the operator used in represented descent is the unique scalar extension. -/
theorem projectOperator_eq (f : (S.conn U).hom (S.conn V) 0)
    (g : L.Space U →L[ℂ] L.Space V) (hg : p.Extends f.val g) :
    p.toHomProjection.projectOperator S L hs U V f = g :=
  p.onOperator_unique hs f g hg

include hs in
/-- Recover the completed classes using any given continuous scalar-extension operators. -/
theorem descent (hl : L.Identifies) {P R : Obj} {b N j : ℕ}
    (pr : Presentation b N j (A.cochain P R) (B.cochain P R) (p.proj P R))
    (rp : Presentation b N j (A.cochain R P) (B.cochain R P) (p.proj R P))
    (pp : Presentation b N j (A.cochain P P) (B.cochain P P) (p.proj P P))
    (rr : Presentation b N j (A.cochain R R) (B.cochain R R) (p.proj R R))
    (extend : ∀ X Y, (S.conn X).hom (S.conn Y) 0 → L.Space X →L[ℂ] L.Space Y)
    (he : ∀ X Y (f : (S.conn X).hom (S.conn Y) 0), p.Extends f.val (extend X Y f))
    (e : Curved.ModuleHomotopyEquiv (L.conn P) (L.conn R)) :
    ∃ l : Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R),
      Curved.Recovers (L.conn P) (L.conn R) e.f.val (extend P R l.f) ∧
      Curved.Recovers (L.conn R) (L.conn P) e.g.val (extend R P l.g) := by
  obtain ⟨l, hf, hg⟩ := representedDescent p.toHomProjection S L hs hl pr rp pp rr e
  rw [p.projectOperator_eq hs l.f _ (he P R l.f)] at hf
  rw [p.projectOperator_eq hs l.g _ (he R P l.g)] at hg
  exact ⟨l, hf, hg⟩

end ModuleProjection
end HomDescent
