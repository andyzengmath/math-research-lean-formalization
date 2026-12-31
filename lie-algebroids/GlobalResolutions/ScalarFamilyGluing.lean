module

public import GlobalResolutions.ScalarFamilyChange
public import GlobalResolutions.ScalarFamilyLocal

@[expose] public section

/-!
# Restriction and gluing on a parameter set

Compatibility is equality of restricted slices on each overlap. The common
representative may be chosen using any covering piece at a parameter.
Uniqueness holds for its class in the family algebra.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {p : ℕ} {U V : Forms E ℝ p} {S : Set E}

/-- Joint smoothness is a property of the restriction to the product domain. -/
theorem smooth_iff_exists (P : Set E) (U : Forms E ℝ p) :
    SmoothForms P U ↔ ∃ a : Space P p, ∀ (x : P) k t,
      ScalarSlice.eval k t (atParam x p a) = U k (x.val, t.val) := by
  constructor
  · exact fun hu => ⟨ofForm hu, fun _ _ _ => rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨V, hv, rfl⟩ := exists_rep a
    refine SmoothForms.of_local fun x hx => ⟨univ, V, isOpen_univ, mem_univ x, ?_, ?_⟩
    · rwa [inter_univ]
    · exact fun y hy k t ht => (ha ⟨y, hy.1⟩ k ⟨t, ht⟩).symm

def restrict (h : S ⊆ P) (p : ℕ) : Balanced.ScalarMap (ringGrade P p) (ringGrade S p) :=
  change (SmoothParameter.restrict h) p

theorem restrict_commutes (h : S ⊆ P) (p : ℕ) :
    (restrict h p).Commutes (dg P p) (dg S p) :=
  change_commutes (SmoothParameter.restrict h) p

theorem restrict_ofForm (h : S ⊆ P) (hu : SmoothForms P U) :
    (restrict h p).hom (ofForm hu) =
      ofForm (hu.changeParameter (SmoothParameter.restrict h)) := rfl

theorem slice_restrict (h : S ⊆ P) (y : S) (a : Space P p) :
    (slice y p).hom ((restrict h p).hom a) =
      (slice ⟨y.val, h y.property⟩ p).hom a := rfl

theorem restrict_trans {T : Set E} (h : S ⊆ P) (k : T ⊆ S) (a : Space P p) :
    (restrict (k.trans h) p).hom a = (restrict k p).hom ((restrict h p).hom a) := rfl

theorem gluing {ι : Type*} (P : Set E) (W : ι → Set E)
    (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)
    (a : ∀ i, Space (P ∩ W i) p)
    (he : ∀ i j x (hx : x ∈ P) (hi : x ∈ W i) (hj : x ∈ W j),
      atParam (P := P ∩ W i) ⟨x, hx, hi⟩ p (a i) =
        atParam (P := P ∩ W j) ⟨x, hx, hj⟩ p (a j)) :
    ∃! b : Space P p, ∀ i, (restrict (inter_subset_left (t := W i)) p).hom b = a i := by
  choose F hF hf using fun i => exists_rep (a i)
  have agree : ∀ i j x, x ∈ P → x ∈ W i → x ∈ W j → Projected.EqOnSlice x (F i) (F j) := by
    intro i j x hx hi hj
    have ha := he i j x hx hi hj
    rw [← hf i, ← hf j] at ha
    exact (ScalarSlice.ofForm_eq_iff ((hF i).slice ⟨hx, hi⟩) ((hF j).slice ⟨hx, hj⟩)).mp ha
  obtain ⟨G, hG, hg⟩ := glue_smoothForms P W F ho hc hF agree
  have h : ∀ i, (restrict (inter_subset_left (t := W i)) p).hom (ofForm hG) = a i := by
    intro i
    rw [← hf i, restrict_ofForm, ofForm_eq_iff]
    exact hg i
  refine ⟨ofForm hG, h, fun b hb => ext fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
  exact congrArg (atParam (P := P ∩ W i) ⟨x.val, x.property, hi⟩ p)
    ((hb i).trans (h i).symm)

end GlobalResolutions.Kernel.Bar.ScalarFamily
