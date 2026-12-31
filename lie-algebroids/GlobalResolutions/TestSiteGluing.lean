module

public import GlobalResolutions.TestSite
public import Mathlib.CategoryTheory.Sites.Sheaf

@[expose] public section

/-!
# Gluing on smooth test opens

Each covering sieve contains a covering family of open inclusions, indexed by the
points of the domain. Applying this again after pullback gives separatedness on
every refinement needed to extend a glued section to the whole sieve.
-/

open CategoryTheory Opposite Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.TestOpen

section Intersection

variable (U : TestOpen) (V W : Set (Fin U.dim → ℝ)) (hv : IsOpen V) (hw : IsOpen W)

/-- The inclusion of the overlap into the first piece. -/
def interLeft : U.cut (V ∩ W) (hv.inter hw) ⟶ U.cut V hv :=
  lift (U.incl (V ∩ W) (hv.inter hw)) V hv fun x hx => by
    rw [ambient_incl U (V ∩ W) (hv.inter hw) hx]
    exact hx.2.1

/-- The inclusion of the overlap into the second piece. -/
def interRight : U.cut (V ∩ W) (hv.inter hw) ⟶ U.cut W hw :=
  lift (U.incl (V ∩ W) (hv.inter hw)) W hw fun x hx => by
    rw [ambient_incl U (V ∩ W) (hv.inter hw) hx]
    exact hx.2.2

theorem ambient_interLeft :
    EqOn (U.interLeft V W hv hw).ambient id (U.domain ∩ (V ∩ W)) := by
  unfold interLeft
  exact (ambient_lift _ _ _ _).trans (ambient_incl U _ _)

theorem ambient_interRight :
    EqOn (U.interRight V W hv hw).ambient id (U.domain ∩ (V ∩ W)) := by
  unfold interRight
  exact (ambient_lift _ _ _ _).trans (ambient_incl U _ _)

end Intersection

/-- A matching family has equal restrictions on the ordinary pairwise overlaps. -/
theorem compatible_on_inter {F : TestOpenᵒᵖ ⥤ Type*} {U : TestOpen} {ι : Type*}
    (W : ι → Set (Fin U.dim → ℝ)) (ho : ∀ i, IsOpen (W i))
    {s : ∀ i, F.obj (op (U.cut (W i) (ho i)))}
    (hs : Presieve.Arrows.Compatible F (fun i => U.incl (W i) (ho i)) s) (i j : ι) :
    F.map (U.interLeft (W i) (W j) (ho i) (ho j)).op (s i) =
      F.map (U.interRight (W i) (W j) (ho i) (ho j)).op (s j) := by
  refine hs i j _ _ _ ?_
  unfold interLeft interRight
  exact (lift_incl _ _ _ _).trans (lift_incl _ _ _ _).symm

/-- Intersecting a test open with a covering family generates a covering sieve. -/
theorem ofArrows_incl_mem (U : TestOpen) {ι : Type*} (W : ι → Set (Fin U.dim → ℝ))
    (ho : ∀ i, IsOpen (W i)) (hc : U.domain ⊆ ⋃ i, W i) :
    Sieve.ofArrows (fun i => U.cut (W i) (ho i)) (fun i => U.incl (W i) (ho i)) ∈
      testTopology U := by
  apply mem_testTopology.mpr
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
  exact ⟨W i, ho i, hi, Sieve.ofArrows_mk _ _ i⟩

/-- For a presheaf of types it suffices to glue on open covers. Matching means that
the two restrictions agree along any smooth maps with equal composites into `U`. -/
theorem isSheaf_iff_gluing (F : TestOpenᵒᵖ ⥤ Type*) :
    Presheaf.IsSheaf testTopology F ↔
      ∀ (U : TestOpen) (ι : Type) (W : ι → Set (Fin U.dim → ℝ)) (ho : ∀ i, IsOpen (W i)),
        (U.domain ⊆ ⋃ i, W i) →
        ∀ (s : ∀ i, F.obj (op (U.cut (W i) (ho i)))),
          Presieve.Arrows.Compatible F (fun i => U.incl (W i) (ho i)) s →
          ∃! t : F.obj (op U), ∀ i, F.map (U.incl (W i) (ho i)).op t = s i := by
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h U ι W ho hc
    exact (Presieve.isSheafFor_arrows_iff F (fun i => U.incl (W i) (ho i))).mp
      (h.isSheafFor _ (ofArrows_incl_mem U W ho hc))
  · intro h
    have refineCover (U : TestOpen) (S : Sieve U) (hS : S ∈ testTopology U) :
        ∃ T : Sieve U, T ≤ S ∧ T ∈ testTopology U ∧ Presieve.IsSheafFor F T.arrows := by
      choose W ho hx hm using fun x : U.domain => mem_testTopology.mp hS x.val x.property
      have hc : U.domain ⊆ ⋃ i, W i := fun x hU =>
        mem_iUnion.mpr ⟨⟨x, hU⟩, hx _⟩
      refine ⟨_, ?_, ofArrows_incl_mem U W ho hc, ?_⟩
      · exact (Sieve.generate_le_iff _ S).mpr (Presieve.ofArrows_le_iff.mpr hm)
      · exact (Presieve.isSheafFor_iff_generate _).mp
          ((Presieve.isSheafFor_arrows_iff F _).mpr (h U U.domain W ho hc))
    intro U S hS
    obtain ⟨T, hTS, hT, hglue⟩ := refineCover U S hS
    refine Presieve.isSheafFor_subsieve_aux F (Sieve.arrows_mono hTS) hglue ?_
    intro V f _
    obtain ⟨R, hR, _, hRglue⟩ := refineCover V _ (testTopology.pullback_stable f hT)
    intro s t₁ t₂ h₁ h₂
    exact hRglue.isSeparatedFor.ext fun _ g hg =>
      (h₁ g (hR g hg)).trans (h₂ g (hR g hg)).symm

/-- The empty family is a cover of any empty test domain. -/
theorem existsUnique_of_isEmpty {F : TestOpenᵒᵖ ⥤ Type*}
    (hF : Presheaf.IsSheaf testTopology F) (U : TestOpen) (hU : U.domain = ∅) :
    ∃! _ : F.obj (op U), True := by
  have hc : U.domain ⊆ ⋃ _ : Empty, (∅ : Set (Fin U.dim → ℝ)) := hU.subset.trans (empty_subset _)
  obtain ⟨s, _, hs⟩ := (isSheaf_iff_gluing F).mp hF U Empty (fun _ => ∅)
    (fun _ => isOpen_empty) hc (fun i => i.elim) (fun i => i.elim)
  exact ⟨s, trivial, fun t _ => hs t fun i => i.elim⟩

end GlobalResolutions.Kernel.Bar.TestOpen
