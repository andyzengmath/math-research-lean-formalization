module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# The integration domain of a kernel word

The closed ordered time simplex has volume 1/N!. Permuting the times
covers the unit cube, with overlaps on the diagonals. The extra cube
directions have volume one. This gives a norm bound on the entire
domain, independent of any partition into linearity chambers.
-/

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace GlobalResolutions.Kernel

abbrev Times (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (Times n) := univ.pi fun _ => Icc (0 : ℝ) 1

def ordered (n : ℕ) : Set (Times n) := {t ∈ cube n | Antitone t}

theorem cube_volume (n : ℕ) : volume (cube n) = 1 := by
  rw [cube, volume_pi_pi]
  simp [Real.volume_Icc]

theorem measurable_cube (n : ℕ) : MeasurableSet (cube n) :=
  (measurableSet_pi (countable_univ : (univ : Set (Fin n)).Countable)).mpr
    (Or.inl fun _ _ => measurableSet_Icc)

theorem measurable_ordered (n : ℕ) : MeasurableSet (ordered n) := by
  let J := {p : Fin n × Fin n // p.1 ≤ p.2}
  have he : ordered n = cube n ∩ ⋂ p : J, {t : Times n | t p.val.2 ≤ t p.val.1} := by
    ext t
    constructor
    · exact fun h => ⟨h.1, mem_iInter.mpr fun p => h.2 p.property⟩
    · exact fun h => ⟨h.1, fun i j hij => mem_iInter.mp h.2 ⟨⟨i,j⟩, hij⟩⟩
  rw [he]
  exact (measurable_cube n).inter (MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))

variable {n : ℕ}

/-- Distinct time coordinates coincide only on a proper linear subspace. -/
theorem injective_ae (n : ℕ) : ∀ᵐ t : Times n ∂volume, Function.Injective t := by
  change ∀ᵐ t : Times n ∂volume, ∀ i j, t i = t j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  let coord := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
  let d : Times n →ₗ[ℝ] ℝ := coord i - coord j
  have hd : d.ker ≠ ⊤ := by
    intro h
    let u : Times n := fun k => if k = j then 1 else 0
    have hu : u ∈ d.ker := by rw [h]; trivial
    change u i - u j = 0 at hu
    simp [u, hij] at hu
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (addHaar_submodule volume _ hd)] with t ht
  intro he
  exact False.elim (ht (show t i - t j = 0 by rw [he, sub_self]))

private theorem reorder (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun t : Times n => t ∘ σ) volume volume := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have he : (fun t : Times n => t ∘ σ) = ⇑e.symm := by
    funext t i
    exact (Equiv.piCongrLeft_symm_apply (fun _ => ℝ) σ t i).symm
  rw [he]
  exact MeasurePreserving.symm e (volume_measurePreserving_piCongrLeft _ _)

/-- The identity includes the empty time tuple. -/
theorem ordered_volume (n : ℕ) : volume (ordered n) = (n.factorial : ℝ≥0∞)⁻¹ := by
  let chamber (σ : Equiv.Perm (Fin n)) := (fun t : Times n => t ∘ σ) ⁻¹' ordered n
  have cover : (⋃ σ, chamber σ) = cube n := by
    ext t
    constructor
    · intro ht
      obtain ⟨σ, hσ⟩ := mem_iUnion.mp ht
      intro i _
      have e := hσ.1 (σ.symm i) (mem_univ _)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using e
    · intro ht
      exact mem_iUnion.mpr ⟨Tuple.sortDesc t, fun i _ => ht _ (mem_univ _),
        Tuple.antitone_sortDesc t⟩
  have disj : Pairwise (fun σ τ => AEDisjoint volume (chamber σ) (chamber τ)) := by
    intro σ τ hστ
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [injective_ae n] with t ht
    rintro ⟨hs, ht'⟩
    have e := Tuple.unique_antitone (f := t) (σ := σ) (τ := τ) hs.2 ht'.2
    exact hστ (Equiv.ext fun i => ht (congrFun e i))
  have vol (σ : Equiv.Perm (Fin n)) : volume (chamber σ) = volume (ordered n) :=
    (reorder σ).measure_preimage (measurable_ordered n).nullMeasurableSet
  have eq := measure_iUnion₀ (f := chamber) disj (fun σ =>
    ((measurable_ordered n).preimage (reorder σ).measurable).nullMeasurableSet)
  rw [cover, cube_volume, tsum_fintype] at eq
  simp only [vol, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at eq
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact eq.symm)

/-- The second index counts the free cube directions, p−1 in the paper. -/
def domain (n d : ℕ) := ordered n ×ˢ cube d

theorem domain_volume (n d : ℕ) : volume (domain n d) = (n.factorial : ℝ≥0∞)⁻¹ := by
  rw [domain, volume_eq_prod, prod_prod, cube_volume, mul_one, ordered_volume]

theorem finite_volume (n d : ℕ) : volume (domain n d) < ∞ := by
  rw [domain_volume, ENNReal.inv_lt_top]
  exact_mod_cast Nat.factorial_pos n

theorem norm_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}
    {f : Times n × Times d → F} {C : ℝ}
    (hf : ∀ᵐ t ∂volume.restrict (domain n d), ‖f t‖ ≤ C) :
    ‖∫ t in domain n d, f t‖ ≤ C / n.factorial := by
  have h := norm_setIntegral_le_of_norm_le_const_ae (finite_volume n d) hf
  simpa only [measureReal_def, domain_volume, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv] using h

end GlobalResolutions.Kernel
