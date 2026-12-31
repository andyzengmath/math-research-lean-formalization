module

public import GlobalResolutions.FamilyFormTest

@[expose] public section

/-!
# Locality of the split dg condition on a parameter set

For a fixed base map the positive fields glue degree by degree.
The relative differential equation can be checked on the covering
pieces, even for a cover with infinitely many members.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {ι : Type*}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ)
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    (W : ι → Set X) (ho : ∀ j, IsOpen (W j)) (hc : P ⊆ ⋃ j, W j)

theorem familyFieldsChange_restrict (b : FamilyFields I σ G) (j : ι) (i : ℕ) :
    (familyFieldsChange G b (SmoothParameter.restrict (inter_subset_left (t := W j))) i).val =
      FiberForm.restrict (W j) (b i).val :=
  funext fun y => funext fun t => ((b i).val ⟨y.val, y.property.1⟩ t).compLinearMap_id

variable (a : ∀ j, FamilyFields I (fun y : ↥(P ∩ W j) => σ ⟨y.val, y.property.1⟩) G)
    (he : ∀ j l (x : P) (hj : x.val ∈ W j) (hl : x.val ∈ W l) i,
      (a j i).val ⟨x.val, x.property, hj⟩ = (a l i).val ⟨x.val, x.property, hl⟩)

include ho hc he in
theorem familyFields_gluing :
    ∃! b : FamilyFields I σ G, ∀ j,
      familyFieldsChange G b (SmoothParameter.restrict (inter_subset_left (t := W j))) = a j := by
  have step (k : ℕ) : ∃! c : Along I σ (G k) (k + 1),
      FiberForm.SmoothOn c ∧ ∀ j, FiberForm.restrict (W j) c = (a j k).val :=
    FiberForm.gluing (fun x t => fiberPoint I (σ x t)) W ho hc
      (fun j => (a j k).val) (fun j => (a j k).property)
      (fun j l x hj hl => he j l x hj hl k)
  choose b hs hb using fun k => (step k).exists
  let B : FamilyFields I σ G := fun k => ⟨b k, hs k⟩
  refine ⟨B, fun j => ?_, fun c hc' => ?_⟩
  · funext k
    exact Subtype.ext ((familyFieldsChange_restrict G W B j k).trans (hb k j))
  · funext k
    apply Subtype.ext
    refine (step k).unique ⟨(c k).property, fun j => ?_⟩ ⟨hs k, hb k⟩
    exact (familyFieldsChange_restrict G W c j k).symm.trans
      (congrArg Subtype.val (congrFun (hc' j) k))

variable [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

include hc in
theorem familyFormMap_commutes_iff_cover (b : FamilyFields I σ G) :
    (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) ↔
      ∀ j,
        let hg := SmoothParameter.restrict (inter_subset_left (s := P) (t := W j))
        (familyFormMap (h.change hg) G (familyFieldsChange G b hg)).Commutes Q
          (ScalarFamily.dg (P ∩ W j) p) := by
  refine ⟨fun hb j => familyFormMap_commutes_change h G b _ hb, fun hl z => ?_⟩
  apply ScalarFamily.ext
  intro x
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc x.property)
  let hg := SmoothParameter.restrict (inter_subset_left (s := P) (t := W j))
  have hh : ((ScalarFamily.change hg p).comp (familyFormMap h G b)).Commutes Q
      (ScalarFamily.dg (P ∩ W j) p) := by
    rw [← familyFormMap_change]
    exact hl j
  exact congrArg (ScalarFamily.atParam (P := P ∩ W j) ⟨x.val, x.property, hj⟩ p) (hh z)

include ho hc he in
theorem familyFields_gluing_commutes
    (hd : ∀ j, (familyFormMap (h.change (SmoothParameter.restrict
      (inter_subset_left (t := W j)))) G (a j)).Commutes Q (ScalarFamily.dg (P ∩ W j) p)) :
    ∃! b : FamilyFields I σ G, (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) ∧
      ∀ j, familyFieldsChange G b (SmoothParameter.restrict (inter_subset_left (t := W j))) =
        a j := by
  obtain ⟨b, hb, hu⟩ := familyFields_gluing (σ := σ) G W ho hc a he
  refine ⟨b, ⟨(familyFormMap_commutes_iff_cover h G W hc Q b).mpr ?_, hb⟩,
    fun c h' => hu c h'.2⟩
  intro j
  dsimp only
  rw [hb j]
  exact hd j

end GlobalResolutions.Kernel.CE
