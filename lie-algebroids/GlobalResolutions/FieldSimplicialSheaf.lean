module

public import GlobalResolutions.FieldSimplexChange
public import GlobalResolutions.SplitSimplicialSheaf
public import GlobalResolutions.TestSiteTransport

@[expose] public section

/-!
# The simplicial sheaf of positive solutions

The fiberwise equivalences of fields and dg maps assemble to an
isomorphism on the test site. The section maps below identify both
substitutions with the direct pullbacks of the fields.
-/

open CategoryTheory Opposite Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.TestOpen
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.CE.FieldSimplex

universe u v

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) (N : Type u) [TopologicalSpace N] [ChartedSpace H N]
    (G : ℕ → Type v) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

/-- Full simplices expressed by their bases and smooth positive fields. -/
def simplicialSheaf : SimplicialObject (Sheaf testTopology (Type (max u v))) :=
  transport (SplitSimplex.simplicialSheaf I N (duals C^∞⟮I, N; ℝ⟯ G) Q)
    (fun p U => FieldSimplex I N G Q U.domain p) (fun p U => equiv Q U.domain p)

def comparison : simplicialSheaf I N G Q ≅
    SplitSimplex.simplicialSheaf I N (duals C^∞⟮I, N; ℝ⟯ G) Q :=
  transportIso (SplitSimplex.simplicialSheaf I N (duals C^∞⟮I, N; ℝ⟯ G) Q)
    (fun p U => FieldSimplex I N G Q U.domain p) (fun p U => equiv Q U.domain p)

theorem sections (p : ℕ) (U : TestOpen) :
    ((simplicialSheaf I N G Q).obj (op ⦋p⦌)).obj.obj (op U) =
      FieldSimplex I N G Q U.domain p := rfl

theorem comparison_apply (p : ℕ) (U : TestOpen) (a : FieldSimplex I N G Q U.domain p) :
    ((comparison I N G Q).hom.app (op ⦋p⦌)).hom.app (op U) a = a.toSplit := rfl

theorem inverse_apply (p : ℕ) (U : TestOpen)
    (a : SplitSimplex I N (duals C^∞⟮I, N; ℝ⟯ G) Q U.domain p) :
    ((comparison I N G Q).inv.app (op ⦋p⦌)).hom.app (op U) a =
      (equiv Q U.domain p).symm a := rfl

theorem parameter_apply (p : ℕ) {V U : TestOpen} (f : V ⟶ U)
    (a : FieldSimplex I N G Q U.domain p) :
    ((simplicialSheaf I N G Q).obj (op ⦋p⦌)).obj.map f.op a = a.change f.smooth :=
  (equiv Q V.domain p).symm_apply_eq.mpr (a.toSplit_change f.smooth).symm

theorem simplex_apply {p q : ℕ} (α : ⦋q⦌ ⟶ ⦋p⦌) (U : TestOpen)
    (a : FieldSimplex I N G Q U.domain p) :
    ((simplicialSheaf I N G Q).map α.op).hom.app (op U) a =
      a.pullback (SSet.stdSimplex.objEquiv.symm α) :=
  (equiv Q U.domain q).symm_apply_eq.mpr
    (a.toSplit_pullback (SSet.stdSimplex.objEquiv.symm α)).symm

theorem empty_sections (p : ℕ) (U : TestOpen) (he : U.domain = ∅) :
    ∃! _ : FieldSimplex I N G Q U.domain p, True :=
  existsUnique_of_isEmpty ((simplicialSheaf I N G Q).obj (op ⦋p⦌)).property U he

end GlobalResolutions.Kernel.CE.FieldSimplex
