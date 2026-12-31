module

public import GlobalResolutions.ScalarFamilyParameter
public import GlobalResolutions.ScalarFamilySimplex
public import GlobalResolutions.ScalarSliceRelabel

@[expose] public section

/-!
# Changes of parameter for scalar families

A smooth parameter map acts by precomposition. Its local ambient extensions
give joint smoothness of the pullback, and only its values on the smaller
domain enter the resulting restricted form.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Set E} {Q : Set F} {R : Set H} {g : F → E} {k : H → F} {p q : ℕ}
    {U : Forms E ℝ p} (hg : SmoothParameter g Q P)

theorem change_mem_subalgebra (a : Space P p) :
    (fun y : Q => (ScalarSlice.relabel (g y) y.val p).hom
      (atParam ⟨g y, hg.maps y.property⟩ p a)) ∈ subalgebra Q p := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  exact ⟨_, hu.changeParameter hg, rfl⟩

def change (p : ℕ) : Balanced.ScalarMap (ringGrade P p) (ringGrade Q p) where
  hom := (AlgHom.pi fun y : Q => (ScalarSlice.relabel (g y) y.val p).hom.comp
    (atParam ⟨g y, hg.maps y.property⟩ p)).codRestrict
      (subalgebra Q p) (change_mem_subalgebra hg)
  preserves ha y := (ScalarSlice.relabel (g y) y.val p).preserves (ha ⟨g y, hg.maps y.property⟩)

theorem slice_change (y : Q) (a : Space P p) :
    (slice y p).hom ((change hg p).hom a) =
      (ScalarSlice.relabel (g y) y.val p).hom
        ((slice ⟨g y, hg.maps y.property⟩ p).hom a) := rfl

theorem change_ofForm (hu : SmoothForms P U) :
    (change hg p).hom (ofForm hu) = ofForm (hu.changeParameter hg) := rfl

theorem change_commutes (p : ℕ) :
    (change hg p).Commutes (dg P p) (dg Q p) :=
  fun a => ext fun y => ScalarSlice.relabel_commutes (g y) y.val p
    (atParam ⟨g y, hg.maps y.property⟩ p a)

theorem change_id (a : Space P p) : (change (SmoothParameter.id P) p).hom a = a := rfl

theorem change_comp (hk : SmoothParameter k R Q) (a : Space P p) :
    (change (hg.comp hk) p).hom a = (change hk p).hom ((change hg p).hom a) := rfl

theorem change_congr {g' : F → E} (hg' : SmoothParameter g' Q P)
    (h : EqOn g g' Q) (a : Space P p) :
    (change hg p).hom a = (change hg' p).hom a := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [change_ofForm, change_ofForm, ofForm_eq_iff]
  intro y hy d t _
  simp only [changeParameter, h hy]

theorem change_pullback (σ : SimplexMap p q) (a : Space P p) :
    (change hg q).hom ((pullback σ P).hom a) =
      (pullback σ Q).hom ((change hg p).hom a) := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [pullback_ofForm, change_ofForm, change_ofForm, pullback_ofForm, ofForm_eq_iff]
  intro y hy d t ht
  rw [σ.changeParameter_pull]

end GlobalResolutions.Kernel.Bar.ScalarFamily
