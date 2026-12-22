module

public import Submersion.PowerIdeal.Hadamard
public import Submersion.PowerIdeal.Distance
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Closedness in the smooth compact-open topology

Use uniform convergence on compact sets of every Fréchet derivative.
At each center the membership test factors through a finite tuple of
coordinate jets. The allowed tuples form a real linear subspace.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.PowerIdeal

abbrev Index (k : ℕ) := (j : Fin k) × (Fin j.val → Fin 3)

def sample (p : Space) (k : ℕ) (f : Ring) (i : Index k) : ℝ :=
  jet (List.ofFn i.2) f.val p

def jetImage (p : Space) (k : ℕ) : Submodule ℝ (Index k → ℝ) where
  carrier := {v | ∃ f ∈ ideal, sample p k f = v}
  zero_mem' := ⟨0, ideal.zero_mem, funext fun _ ↦ flat_zero _ _⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f+g, ideal.add_mem hf hg, funext fun _ ↦ jet_add _ _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨f, hf, rfl⟩
    exact ⟨scalar a * f, ideal.mul_mem_left _ hf, funext fun _ ↦ jet_scalar _ _ _ _⟩

theorem finite_test (f : Ring) : f ∈ ideal ↔
    ∀ n, sample (center n) (3 * order n - 2) f ∈ jetImage (center n) (3 * order n - 2) := by
  refine ⟨fun h _ ↦ ⟨f, h, rfl⟩, fun h ↦ local_characterization.mpr ?_⟩
  intro n
  obtain ⟨g, hg, eq⟩ := h n
  have zero : Vanish (center n) (3 * order n - 2) (f-g) := by
    intro w hw
    have same := congrFun eq (⟨⟨w.length, hw⟩, w.get⟩ : Index (3 * order n - 2))
    rw [jet_sub, sub_eq_zero]
    simpa only [sample, List.ofFn_get] using same.symm
  have a := jet_kernel_mem zero
  rw [map_sub] at a
  simpa using (localIdeal n).add_mem a (local_characterization.mp hg n)

/-- The compact-open topology of all derivatives, including order zero. -/
def fields (f : Ring) (k : ℕ) :
    C(Space, ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Space) ℝ) :=
  ⟨iteratedFDeriv ℝ k f.val, (reg f).continuous_iteratedFDeriv (by simp)⟩

abbrev smoothTopology : TopologicalSpace Ring := TopologicalSpace.induced fields inferInstance

theorem sample_continuous (p : Space) (k : ℕ) :
    @Continuous Ring _ smoothTopology _ (sample p k) := by
  let _ : TopologicalSpace Ring := smoothTopology
  have all : Continuous fields := continuous_induced_dom
  apply continuous_pi
  intro i
  let w := List.ofFn i.2
  obtain ⟨v, eq⟩ := jet_directions w
  change Continuous (fun f : Ring ↦ jet w f.val p)
  simp_rw [eq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length ↦ Space) ℝ v).continuous.comp
    (((continuous_apply w.length).comp all).eval_const p)

theorem closed : @IsClosed Ring smoothTopology (ideal : Set Ring) := by
  let _ : TopologicalSpace Ring := smoothTopology
  have eq : (ideal : Set Ring) = ⋂ n, sample (center n) (3 * order n - 2) ⁻¹'
      (jetImage (center n) (3 * order n - 2) : Set _) :=
    Set.ext fun f ↦ by rw [mem_iInter]; exact finite_test f
  rw [eq]
  exact isClosed_iInter fun n ↦ (jetImage _ _).isClosed_of_finiteDimensional.preimage
    (sample_continuous _ _)

theorem zeros (x : Space) : (∀ f ∈ ideal, f.val x = 0) ↔ x ∈ centers := by
  refine ⟨fun h ↦ (common_zero x).mp (fun i ↦ h _ (generator row i).property), ?_⟩
  intro hx f hf
  obtain ⟨c, rfl⟩ := mem_iff.mp hf
  rw [combine_val]
  exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ((common_zero x).mpr hx i)

/-- The analytic conclusions of the closed-ideal appendix for the actual row. -/
theorem closed_ideal :
    @IsClosed Ring smoothTopology (ideal : Set Ring) ∧
    (∀ f : Ring, (∀ x ∈ centers, ∀ k, iteratedFDeriv ℝ k f.val x = 0) → f ∈ ideal) ∧
    (∀ K : Set Space, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧
      ∀ x ∈ K, C * infDist x centers ^ α ≤ energy x) ∧
    (∀ α : ℝ, ∃ n, ∀ C : ℝ, 0 < C →
      ∃ᶠ x in 𝓝 (center n), energy x < C * infDist x centers ^ α) := by
  refine ⟨closed, fun _ h ↦ flat_mem fun n ↦ flat_of_frechet (h _ (mem_range_self n)),
    ?_, no_uniform_exponent⟩
  intro K hK
  obtain ⟨C, p, N, n, e⟩ := compact_inequality hK
  exact ⟨C, p, N, by exact_mod_cast n, fun x hx ↦ by simpa using e x hx⟩

end Submersion.PowerIdeal
