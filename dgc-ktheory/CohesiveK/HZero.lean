module

public import CohesiveK.HomComplex

/-!
# Composition on H⁰

The graded composition rule makes commutator boundaries a two-sided ideal
among the degree-zero cocycles. Composition of the actual quotient classes
is therefore defined without choosing representatives.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G B : Bounded A}

abbrev HZero (E F : Bounded A) := homCohomology E F 0

theorem exists_representative (z : HZero E F) :
    ∃ (f : E.Space →ₗ[k] F.Space) (h : Closed E F f), h.classOf = z := by
  induction z using Quotient.inductionOn with
  | _ w => exact ⟨w.val, mem_homCycles_zero.mp w.property, rfl⟩

namespace Closed

variable {f f' : E.Space →ₗ[k] F.Space} {g g' : F.Space →ₗ[k] G.Space}

theorem comp_class_left (hg : Closed F G g) {hf : Closed E F f} {hf' : Closed E F f'}
    (e : hf.classOf = hf'.classOf) : (hg.comp hf).classOf = (hg.comp hf').classOf := by
  obtain ⟨s, hs, eq⟩ := Submodule.mem_map.mp ((hf.class_eq_iff hf').mp e)
  have z : commutator F G 0 g = 0 := (mem_homCycles_zero.mpr hg).2
  apply ((hg.comp hf).class_eq_iff _).mpr
  refine Submodule.mem_map.mpr ⟨g.comp s, ?_, ?_⟩
  · simpa only [zero_add] using homSpace_comp (mem_homCycles_zero.mpr hg).1 hs
  · have h := commutator_comp (E := E) (F := F) (G := G) (-1) 0 g s
    rw [zero_add, z, LinearMap.zero_comp, zero_add, zpow_zero, one_smul, eq,
      LinearMap.comp_sub] at h
    exact h

theorem comp_class_right (hf : Closed E F f) {hg : Closed F G g} {hg' : Closed F G g'}
    (e : hg.classOf = hg'.classOf) : (hg.comp hf).classOf = (hg'.comp hf).classOf := by
  obtain ⟨s, hs, eq⟩ := Submodule.mem_map.mp ((hg.class_eq_iff hg').mp e)
  have z : commutator E F 0 f = 0 := (mem_homCycles_zero.mpr hf).2
  apply ((hg.comp hf).class_eq_iff _).mpr
  refine Submodule.mem_map.mpr ⟨s.comp f, ?_, ?_⟩
  · simpa only [add_zero] using homSpace_comp hs (mem_homCycles_zero.mpr hf).1
  · have h := commutator_comp (E := E) (F := F) (G := G) 0 (-1) s f
    rw [add_zero, z, LinearMap.comp_zero, smul_zero, add_zero, eq, LinearMap.sub_comp] at h
    exact h

end Closed

/-- Composition in diagram order on the quotient by boundaries. -/
def hComp : HZero E F → HZero F G → HZero E G :=
  Quotient.lift₂ (fun (f : homCycles E F 0) (g : homCycles F G 0) ↦
    ((mem_homCycles_zero.mp g.property).comp (mem_homCycles_zero.mp f.property)).classOf)
    (by
      intro f g f' g' e d
      have hf := mem_homCycles_zero.mp f.property
      have hf' := mem_homCycles_zero.mp f'.property
      have hg := mem_homCycles_zero.mp g.property
      have hg' := mem_homCycles_zero.mp g'.property
      have ef : hf.classOf = hf'.classOf := Quotient.sound e
      have eg : hg.classOf = hg'.classOf := Quotient.sound d
      exact (hg.comp_class_left ef).trans (hf'.comp_class_right eg))

theorem hComp_class {f : E.Space →ₗ[k] F.Space} {g : F.Space →ₗ[k] G.Space}
    (hf : Closed E F f) (hg : Closed F G g) :
    hComp hf.classOf hg.classOf = (hg.comp hf).classOf := rfl

theorem hComp_id (z : HZero E F) : hComp z (Closed.id F).classOf = z := by
  obtain ⟨f, hf, rfl⟩ := exists_representative z
  rfl

theorem id_hComp (z : HZero E F) : hComp (Closed.id E).classOf z = z := by
  obtain ⟨f, hf, rfl⟩ := exists_representative z
  rfl

theorem hComp_assoc (x : HZero E F) (y : HZero F G) (z : HZero G B) :
    hComp (hComp x y) z = hComp x (hComp y z) := by
  obtain ⟨f, hf, rfl⟩ := exists_representative x
  obtain ⟨g, hg, rfl⟩ := exists_representative y
  obtain ⟨r, hr, rfl⟩ := exists_representative z
  rfl

namespace Closed

variable {f g : E.Space →ₗ[k] F.Space}

theorem add (hf : Closed E F f) (hg : Closed E F g) : Closed E F (f + g) :=
  mem_homCycles_zero.mp (add_mem (mem_homCycles_zero.mpr hf) (mem_homCycles_zero.mpr hg))

theorem smul (hf : Closed E F f) (a : k) : Closed E F (a • f) :=
  mem_homCycles_zero.mp (Submodule.smul_mem _ a (mem_homCycles_zero.mpr hf))

theorem class_congr (hf : Closed E F f) (hg : Closed E F g) (e : f = g) :
    hf.classOf = hg.classOf := by subst g; rfl

theorem class_add (hf : Closed E F f) (hg : Closed E F g) :
    hf.classOf + hg.classOf = (hf.add hg).classOf := rfl

theorem class_smul (hf : Closed E F f) (a : k) :
    a • hf.classOf = (hf.smul a).classOf := rfl

end Closed

theorem add_hComp (x y : HZero E F) (z : HZero F G) :
    hComp (x + y) z = hComp x z + hComp y z := by
  obtain ⟨f, hf, rfl⟩ := exists_representative x
  obtain ⟨g, hg, rfl⟩ := exists_representative y
  obtain ⟨r, hr, rfl⟩ := exists_representative z
  rw [hf.class_add, hComp_class, hComp_class, hComp_class, Closed.class_add]
  exact Closed.class_congr _ _ (LinearMap.comp_add _ _ _)

theorem hComp_add (x : HZero E F) (y z : HZero F G) :
    hComp x (y + z) = hComp x y + hComp x z := by
  obtain ⟨f, hf, rfl⟩ := exists_representative x
  obtain ⟨g, hg, rfl⟩ := exists_representative y
  obtain ⟨r, hr, rfl⟩ := exists_representative z
  rw [hg.class_add, hComp_class, hComp_class, hComp_class, Closed.class_add]

theorem smul_hComp (a : k) (x : HZero E F) (y : HZero F G) :
    hComp (a • x) y = a • hComp x y := by
  obtain ⟨f, hf, rfl⟩ := exists_representative x
  obtain ⟨g, hg, rfl⟩ := exists_representative y
  rw [hf.class_smul, hComp_class, hComp_class, Closed.class_smul]
  exact Closed.class_congr _ _ (LinearMap.comp_smul _ _ _)

theorem hComp_smul (x : HZero E F) (a : k) (y : HZero F G) :
    hComp x (a • y) = a • hComp x y := by
  obtain ⟨f, hf, rfl⟩ := exists_representative x
  obtain ⟨g, hg, rfl⟩ := exists_representative y
  rw [hg.class_smul, hComp_class, hComp_class, Closed.class_smul]

theorem homotopyEquiv_iff_inverse :
    HomotopyEquiv E F ↔ ∃ (x : HZero E F) (y : HZero F E),
      hComp x y = (Closed.id E).classOf ∧ hComp y x = (Closed.id F).classOf := by
  rw [homotopyEquiv_iff_hZero]
  constructor
  · rintro ⟨f, g, hf, hg, hl, hr⟩
    exact ⟨hf.classOf, hg.classOf, hl, hr⟩
  · rintro ⟨x, y, hl, hr⟩
    obtain ⟨f, hf, rfl⟩ := exists_representative x
    obtain ⟨g, hg, rfl⟩ := exists_representative y
    exact ⟨f, g, hf, hg, hl, hr⟩

end CohesiveK.Bounded
