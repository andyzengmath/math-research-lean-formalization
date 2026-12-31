module

public import GlobalResolutions.ScalarFamilyGluing
public import GlobalResolutions.CEExtension

@[expose] public section

/-!
# Gluing graded algebra maps into relative scalar forms

A compatible family of maps from a fixed graded algebra glues one value
at a time. Restriction detects the algebra laws, preservation of degree,
and commutation with the relative differential.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {ι E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Ring A] [Algebra ℝ A] {B : Balanced.RingGrade A} {p : ℕ}

section Cover

variable {P : Set E} (W : ι → Set E) (hc : P ⊆ ⋃ i, W i)

include hc in
theorem ext_of_restrict {a b : Space P p}
    (h : ∀ i, (restrict (inter_subset_left (t := W i)) p).hom a =
      (restrict (inter_subset_left (t := W i)) p).hom b) : a = b := by
  refine ext fun x => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
  exact congrArg (atParam (P := P ∩ W i) ⟨x.val, x.property, hi⟩ p) (h i)

include hc in
theorem scalarMap_ext_of_restrict {Φ Ψ : Balanced.ScalarMap B (ringGrade P p)}
    (h : ∀ i, (restrict (inter_subset_left (t := W i)) p).comp Φ =
      (restrict (inter_subset_left (t := W i)) p).comp Ψ) : Φ = Ψ :=
  CE.scalarMap_ext fun z => ext_of_restrict W hc fun i =>
    congrArg (fun f => f.hom z) (h i)

include hc in
theorem scalarMap_commutes_iff_cover (Q : Balanced.Differential B)
    (Φ : Balanced.ScalarMap B (ringGrade P p)) :
    Φ.Commutes Q (dg P p) ↔ ∀ i,
      ((restrict (inter_subset_left (t := W i)) p).comp Φ).Commutes Q (dg (P ∩ W i) p) := by
  constructor
  · intro h i z
    exact (congrArg (restrict (inter_subset_left (t := W i)) p).hom (h z)).trans
      (restrict_commutes _ p _)
  · intro h z
    refine ext_of_restrict W hc fun i => ?_
    exact (h i z).trans (restrict_commutes _ p _).symm

end Cover

variable (P : Set E) (W : ι → Set E) (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)
    (Φ : ∀ i, Balanced.ScalarMap B (ringGrade (P ∩ W i) p))
    (he : ∀ i j x (hx : x ∈ P) (hi : x ∈ W i) (hj : x ∈ W j) z,
      atParam (P := P ∩ W i) ⟨x, hx, hi⟩ p ((Φ i).hom z) =
        atParam (P := P ∩ W j) ⟨x, hx, hj⟩ p ((Φ j).hom z))

include ho hc he in
theorem scalarMap_gluing :
    ∃! Ψ : Balanced.ScalarMap B (ringGrade P p), ∀ i,
      (restrict (inter_subset_left (t := W i)) p).comp Ψ = Φ i := by
  choose f hf using fun z => (gluing P W ho hc (fun i => (Φ i).hom z)
    (fun i j x hx hi hj => he i j x hx hi hj z)).exists
  let F : A →ₐ[ℝ] Space P p :=
    { toFun := f
      map_zero' := by
        refine ext_of_restrict W hc fun i => ?_
        rw [hf, map_zero, map_zero]
      map_one' := by
        refine ext_of_restrict W hc fun i => ?_
        rw [hf, map_one, map_one]
      map_add' a b := by
        refine ext_of_restrict W hc fun i => ?_
        rw [hf, map_add, map_add, hf, hf]
      map_mul' a b := by
        refine ext_of_restrict W hc fun i => ?_
        rw [hf, map_mul, map_mul, hf, hf]
      commutes' c := by
        refine ext_of_restrict W hc fun i => ?_
        rw [hf, AlgHom.commutes, AlgHom.commutes] }
  have hF : ∀ {j : ℤ} {z : A}, z ∈ B.grade.part j →
      F z ∈ (ringGrade P p).grade.part j := by
    intro j z hz x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc x.property)
    let y : ↥(P ∩ W i) := ⟨x.val, x.property, hi⟩
    change atParam y p ((restrict (inter_subset_left (t := W i)) p).hom (f z)) ∈ _
    rw [hf]
    exact (Φ i).preserves hz y
  let Ψ : Balanced.ScalarMap B (ringGrade P p) := ⟨F, hF⟩
  have hΨ : ∀ i, (restrict (inter_subset_left (t := W i)) p).comp Ψ = Φ i :=
    fun i => CE.scalarMap_ext fun z => hf z i
  exact ⟨Ψ, hΨ, fun Ψ' hΨ' => scalarMap_ext_of_restrict W hc fun i =>
    (hΨ' i).trans (hΨ i).symm⟩

include ho hc he in
theorem scalarMap_gluing_commutes (Q : Balanced.Differential B)
    (hd : ∀ i, (Φ i).Commutes Q (dg (P ∩ W i) p)) :
    ∃! Ψ : Balanced.ScalarMap B (ringGrade P p), Ψ.Commutes Q (dg P p) ∧
      ∀ i, (restrict (inter_subset_left (t := W i)) p).comp Ψ = Φ i := by
  obtain ⟨Ψ, hΨ, hu⟩ := scalarMap_gluing P W ho hc Φ he
  refine ⟨Ψ, ⟨(scalarMap_commutes_iff_cover W hc Q Ψ).mpr ?_, hΨ⟩,
    fun Ψ' hΨ' => hu Ψ' hΨ'.2⟩
  intro i
  rw [hΨ i]
  exact hd i

end GlobalResolutions.Kernel.Bar.ScalarFamily
