module

public import GlobalResolutions.FamilyEquations
public import GlobalResolutions.SplitSimplex

@[expose] public section

/-!
# The description by fields, with variable base

The positive slots range over every natural index. For a fixed
simplex the tests depend only on the degrees that can contribute.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p q r : ℕ}

structure FieldSimplex (I : ModelWithCorners ℝ F H) (N : Type*) [TopologicalSpace N]
    [ChartedSpace H N] (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (P : Set X) (p : ℕ) where
  base : P → ↥(ordered p) → N
  joint : Joint I base
  fields : FamilyFields I base G
  equations : FamilyEquations joint G fields Q

namespace FieldSimplex

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    {Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))}

def toSplit (a : FieldSimplex I N G Q P p) : SplitSimplex I N (duals C^∞⟮I, N; ℝ⟯ G) Q P p where
  base := a.base
  joint := a.joint
  map := familyFormMap a.joint G a.fields
  coeff := scalarMap_ext (familyFormMap_coeff a.joint G a.fields)
  commutes := (equations_iff_commutes a.joint G a.fields Q).mp a.equations

theorem toSplit_injective :
    Function.Injective (toSplit (I := I) (N := N) (G := G) (Q := Q) (P := P) (p := p)) := by
  rintro ⟨σ, hσ, b, hb⟩ ⟨τ, hτ, c, hc⟩ he
  have heq : σ = τ := congrArg SplitSimplex.base he
  subst τ
  have hm : familyFormMap hσ G b = familyFormMap hσ G c := congrArg SplitSimplex.map he
  have h : (familyFormMap hσ G c).comp (inclusion C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) =
      functions hσ := scalarMap_ext (familyFormMap_coeff hσ G c)
  have eq : b = c := (unique_familyFormMap hσ G _ h).unique hm rfl
  subst c
  rfl

theorem toSplit_surjective :
    Function.Surjective (toSplit (I := I) (N := N) (G := G) (Q := Q) (P := P) (p := p)) := by
  intro a
  obtain ⟨b, hb, _⟩ := unique_familyFormMap a.joint G a.map a.coeff
  have he : FamilyEquations a.joint G b Q := by
    rw [equations_iff_commutes, hb]
    exact a.commutes
  exact ⟨⟨a.base, a.joint, b, he⟩, SplitSimplex.ext rfl hb⟩

def equiv (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (P : Set X) (p : ℕ) :
    FieldSimplex I N G Q P p ≃ SplitSimplex I N (duals C^∞⟮I, N; ℝ⟯ G) Q P p :=
  Equiv.ofBijective toSplit ⟨toSplit_injective, toSplit_surjective⟩

theorem equiv_apply (a : FieldSimplex I N G Q P p) :
    equiv Q P p a = a.toSplit := rfl

theorem equiv_symm_base (a : SplitSimplex I N (duals C^∞⟮I, N; ℝ⟯ G) Q P p) :
    ((equiv Q P p).symm a).base = a.base :=
  congrArg SplitSimplex.base ((equiv Q P p).apply_symm_apply a)

theorem equiv_symm_map (a : SplitSimplex I N (duals C^∞⟮I, N; ℝ⟯ G) Q P p) :
    let b := (equiv Q P p).symm a
    familyFormMap b.joint G b.fields = a.map :=
  congrArg SplitSimplex.map ((equiv Q P p).apply_symm_apply a)

end FieldSimplex

end GlobalResolutions.Kernel.CE
