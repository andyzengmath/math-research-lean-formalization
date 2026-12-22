module

public import Submersion.Formal.Monomials
public import Submersion.Division.Divisor

/-!
# A summable Borel series after rescaling the base only

For each degree the first lower-order derivative bounds
improve by at least one inverse dilation factor. The constants
for the finitely many remaining indices can depend on the order.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def stretch (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℝ) :
    (Coord d × P) →L[ℝ] (Coord d × P) :=
  (r • ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _)

theorem stretch_norm (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : ℝ} (h : 1 ≤ r) : ‖stretch d P r‖ ≤ r := by
  have p : 0 ≤ r := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ p
  intro z
  change ‖(r • z.1, z.2)‖ ≤ _
  rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg p, Prod.norm_def]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) p)
    ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) h))

def rescale (m : Index d) (r : ℝ) (f : Smooth (Coord d × P)) : Smooth (Coord d × P) :=
  ⟨fun z ↦ (r^m.degree)⁻¹ • f.val (stretch d P r z),
    ((smooth f).comp (stretch d P r).contDiff).const_smul (r^m.degree)⁻¹⟩

theorem rescale_bound (m : Index d) {r : ℝ} (h : 1 ≤ r) (f : Smooth (Coord d × P))
    (j : ℕ) {C : ℝ} (bound : ∀ z, ‖iteratedFDeriv ℝ j f.val z‖ ≤ C) (z) :
    ‖iteratedFDeriv ℝ j (rescale m r f).val z‖ ≤ (r^m.degree)⁻¹ * (C*r^j) := by
  have p : 0 < r := by linarith
  let L := stretch d P r
  have s : ContDiff ℝ ∞ (f.val ∘ L) := (smooth f).comp L.contDiff
  change ‖iteratedFDeriv ℝ j (fun x ↦ (r^m.degree)⁻¹ • (f.val ∘ L) x) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (s.contDiffAt.of_le (by simp)),
    L.iteratedFDeriv_comp_right (smooth f) z (by simp), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (r^m.degree)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    _ _).trans ?_) (by positivity)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (bound _) (pow_le_pow_left₀ (norm_nonneg L) (stretch_norm d P h) _)
    (by positivity) ((norm_nonneg _).trans (bound z))

theorem choose_scale (m : Index d) {ε : ℝ} (p : 0 < ε) (C : ℕ → ℝ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ j < m.degree, (r^m.degree)⁻¹ * (C j*r^j) ≤ ε := by
  let A := ∑ j ∈ Finset.range m.degree, |C j|
  let r := 1 + A/ε
  have a : 0 ≤ A := by unfold A; positivity
  have h : 1 ≤ r := le_add_of_nonneg_right (div_nonneg a p.le)
  have pos : 0 < r := by linarith
  refine ⟨r, h, fun j hj ↦ ?_⟩
  have le : C j ≤ A := (le_abs_self _).trans (Finset.single_le_sum
    (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hj))
  have lo : C j ≤ ε*r := le.trans (by unfold r; field_simp; linarith)
  rw [inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ε*r*r^j := mul_le_mul_of_nonneg_right lo (by positivity)
    _ = r^(j+1)*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hj) p.le

theorem dilation_majorant (F : Index d → Smooth (Coord d × P))
    (cp : ∀ m, HasCompactSupport (F m).val) :
    ∃ r : Index d → ℝ, (∀ m, 1 ≤ r m) ∧ ∃ v : ℕ → Index d → ℝ,
      (∀ j, Summable (v j)) ∧ ∀ j m z,
        ‖iteratedFDeriv ℝ j (rescale m (r m) (F m)).val z‖ ≤ v j m := by
  classical
  have bounds (m) (j : ℕ) := ((cp m).iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    ((smooth (F m)).continuous_iteratedFDeriv (by simp))
  choose C b using bounds
  let _ : Countable (Index d) := Countable.of_equiv (Fin d → ℕ) Finsupp.equivFunOnFinite.symm
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Index d)
  let ε (m : Index d) := (1/2 : ℝ) ^ e m
  have sum : Summable ε :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp_injective he
  choose r h small using fun m ↦ choose_scale m (show 0 < ε m by unfold ε; positivity) (C m)
  let v (j : ℕ) (m : Index d) :=
    if j < m.degree then ε m else (r m^m.degree)⁻¹ * (C m j*r m^j)
  refine ⟨r, h, v, ?_, ?_⟩
  · intro j
    refine (summable_congr_cofinite (f := ε) ?_).mp sum
    filter_upwards [(Finsupp.finite_of_degree_le (σ := Fin d) j).compl_mem_cofinite] with m hm
    exact (ite_eq_left (lt_of_not_ge hm)).symm
  intro j m z
  refine (rescale_bound m (h m) (F m) j (b m j) z).trans ?_
  unfold v
  split
  · exact small m j (by assumption)
  · exact le_rfl

end Submersion.Formal
