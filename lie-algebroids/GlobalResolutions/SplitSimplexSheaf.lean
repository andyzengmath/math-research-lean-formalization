module

public import GlobalResolutions.SplitSimplexGluing
public import GlobalResolutions.TestSiteGluing

@[expose] public section

/-!
# Full split dg maps on the smooth test site
-/

open CategoryTheory Opposite Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.TestOpen
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.CE.SplitSimplex

universe u v

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) (N : Type u) [TopologicalSpace N] [ChartedSpace H N]
    (E : ℕ → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E))

/-- At each simplicial degree every smooth map of test opens acts by substitution. -/
def presheaf (p : ℕ) : TestOpenᵒᵖ ⥤ Type (max u v) where
  obj U := SplitSimplex I N E Q (unop U).domain p
  map f := ↾fun a => a.change f.unop.smooth
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (a.change_congr _ (SmoothParameter.id _) (ambient_id (unop U))).trans a.change_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (a.change_congr _ (f.unop.smooth.comp g.unop.smooth)
      (ambient_comp g.unop f.unop)).trans (a.change_comp _ _)

theorem presheaf_map (p : ℕ) {V U : TestOpen} (f : V ⟶ U)
    (a : SplitSimplex I N E Q U.domain p) :
    (presheaf I N E Q p).map f.op a = a.change f.smooth := rfl

theorem presheaf_map_incl (p : ℕ) (U : TestOpen) (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W)
    (a : SplitSimplex I N E Q U.domain p) :
    (presheaf I N E Q p).map (U.incl W ho).op a = a.restrict (inter_subset_left (t := W)) :=
  a.change_congr (U.incl W ho).smooth (SmoothParameter.restrict inter_subset_left)
    (ambient_incl U W ho)

theorem isSheaf (p : ℕ) : Presheaf.IsSheaf testTopology (presheaf I N E Q p) := by
  apply (isSheaf_iff_gluing _).mpr
  intro U ι W ho hc s hs
  change ∀ i, SplitSimplex I N E Q (U.domain ∩ W i) p at s
  have matchOn (i j : ι) :
      (s i).restrict (inter_subset_inter_right U.domain (inter_subset_left (t := W j))) =
        (s j).restrict (inter_subset_inter_right U.domain (inter_subset_right (s := W i))) := by
    have h := compatible_on_inter W ho hs i j
    exact ((s i).change_congr (U.interLeft _ _ (ho i) (ho j)).smooth
      (SmoothParameter.restrict (inter_subset_inter_right U.domain inter_subset_left))
      (ambient_interLeft U _ _ (ho i) (ho j))).symm.trans
      (h.trans ((s j).change_congr (U.interRight _ _ (ho i) (ho j)).smooth
        (SmoothParameter.restrict (inter_subset_inter_right U.domain inter_subset_right))
        (ambient_interRight U _ _ (ho i) (ho j))))
  refine (existsUnique_congr ?_).mpr (gluing W ho hc s matchOn)
  intro a
  exact forall_congr' fun i => iff_of_eq
    (congrArg (· = s i) (presheaf_map_incl I N E Q p U (W i) (ho i) a))

def sheaf (p : ℕ) : Sheaf testTopology (Type (max u v)) :=
  ⟨presheaf I N E Q p, isSheaf I N E Q p⟩

end GlobalResolutions.Kernel.CE.SplitSimplex
